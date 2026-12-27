import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2`.
Each cube in `bin2` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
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

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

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
    cases h : Nat.beq (Nat.mod m 2) 0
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

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private theorem refute_via_eq {F1 F2 : List (Nat × Nat)} {a : Nat → Bool}
    (heq : F1 = F2) (href : (∀ cl ∈ F2, validCl a cl) → False)
    (h1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False :=
  href (heq ▸ h1)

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

private def clausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1581345, 25, 26, 37, 70), [(129, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x9231e0020a4a6037ea34c74006298c829474a5f280e3aa4c361ee3d880d593a4a1c1ba4d2cc6d31c,
0x6e9c995a5ea3ec40864604de4afa069c591b9041c7c004953c7ea368f1e2976627fdda51d9072620,
0xc7592c79e797e65781e264138c7df87fe598dc891aebeaec23c7c004a5f27ea36a5e20355f792a5a,
0x4a5fa8da20929ba72659b326c7ddf451b20001f87fe598dc891aebeaec23c80004bd3798db67d31c,
0xc87227258e70a619a5bcc7c0098a6c71322001f77d146c8400c7592c79e797e65781c4789904e320,
0x9696c7bb24001f72366ac8c0051aec237200031f6cf206298c829474a6038e8368f620929ba966cc,
0x6d9427de33981e4c900051b2030821bef20003255b1f78ce60793260020d7ba33c940078089c8323,
0x90a430d4319e29403f26001b3afec7b32cd6f1da076c2b3b245007b8ea0348720c98e122e4e1c294,
0x17256b406ea8439021579edb841c065e6967d88e22d788b24410e4375c06001405707b370e1939d8,
0x780c895ac1224060000696697205214b47b3848b93a941c006001f7969e468dd5c14e8c99da986bf,
0x76a64b0823c9c006298c82a0791abd7958e777244bd3798db6c94065616c76a647dc23b0b2400006,
0x976c67686b64327001435b1f7a5df2c9de297665769e76412d1a6b01884fa3b270019263a07919dd,
0xa9c07a168627f29000210465e9e4513669bca4007e1ff8dec61af2800158c9e0a7e1ff8dd92795e2,
0x79c89b14810014e4b6263708b3864e92e72189d525a5ca7c1ea528d0da377fb2997c1b9e4d9a6c51,
0x881c992eff08c1dbfae179b29001e7996c5788894d2c43624e1932900259a5ec66e8817c52154329,
0xcac00755e468f2a001e5af6ba81a07775a664328205f7969dc75672373294b5407ea3678a5d98a65,
0x96697b0a5c7c5f208e5f3214e4852db048b332941672b2584190aa20c406001a36a1891986314e79,
0x75bcb0acec8325caa33969f7c80004bd3798db6c9727ca59263a0a81e46776bd9c006caa5a7de09,
0xa58817c5f24714e26a431048100233981dcca4007de06969a6757270019263a07919ddaf670b1ebf,
0x8c619cb8006c64c866444ae01cb40048685ca9616e1072224c53615cb0006d5052124c53615ca800,
0x970816db2e03041a8c21992fe6f0810024290c358df2c7ea349f01b97c21a8c3e585b52132d83244,
0x585646d4843fe44cc0005cdb52132dcbc00cb80c106a308664bf9bccb800ca606c9da6b1b05754e8,
0xcb5facb00c02aadcb4008d23c9f01b97ef31064290c31cbe9518811a7c3a585b82232dcb40083107,
0x41ded93d07001f7826c669b053a32da59f17c92448441a1437529713fcfa46f2d001b6cba5c74b30,
0xadcd08d6941341faad07001beaac20a50311be42acc0ccb800c15d20e0e8a140c102ad5dd672560c,
0x18827909219f40c7ea341b2b3ac800adeb23423502a422b6370d6b2002967c9211890769b0dc3b2e,
0xbc851cb633981bc991dfbcd2441db6cb8e869ab220400c14e83a000cc177220845872e0030dc3ab2,
0x8d2959f011aae9f0803a585b82224c59e197512b9129c804110000c02aadac800646b241c0020546,
0x41c0074838a8686118a0b1aa4096370801ba52790c507001b641f05748e8cc2b290a43cb03109dfa,
0x4846241eb76f915aac20a503190a79032b374838a868611ac60941b8dc110011941d9162cd08d511,
0x8f481001ba2254022c69898dc3864e92e722060dc9633c8a60518516f2619902177ef349011a59f2,
0x5d564a160c7b4ff72e2c41c0052971264fa46d0700233981d26f1be98664a86af084208eaf90b42f,
0x9123186632001d42662c8880022080911233fe01001119523293e2244400751d14d9110010720037,
0x1064290c339390725a5483232a1407ab5116e201204005d571202540020c72e01889454d8b56b0cd,
0x26907001b82208a5dc8da5df22014d2280083201912962288a000818356c7de09b1a97c05f17c94e,
0x85dfbe5240be3d0b6348e9fa08280abc3807a932040022975584fa59329c9e977c9f15391c10643,
0x9826e77d1c001f72366e44400835089b90700140898dc9c88150907835ccc9633981d26f261992a1,
0x6b136001e797d074716c825a6c0632b904190a71368a6a390700023086f08c80088e1ca3a0100233,
0x51af930881003053a0812040092efa7316c309a6c0b053a08d1064322ac65d60c72e2251536304b5,
0x86680002f9c04c24d800635916f261990c2086f941c0080507500dc9c9362058d645bc9866416821,
0x18004da3297e646f2fec8c4190a43b18358dc1b9f1faa172a585b8222808324c536154d80091231,
0x837258ce60749bc992a1aca4290e3277c358f6f90b6347ea85ca9616e08859e80750998323b93215,
0x7f4066ceccb3720796bdaeac381ddd789c46432804543204856d9b750142898dc92e7241f053a136,
0x4659b31f87d547044006e03e222ad5ddd31064356d385009b7461a9ea4c242198ec110031f7d724,
0x7e2977c8389508a0008d22a974b5f222800965f85b1477ddf598ecc6cc81001b64bd626cc856dc3b,
0x41e9610c4211178044007c880951234ac382667a41c005dc4122947495f87ca972280075a7a2296c,
0x242194ad2b0008b10c425e136001f2495d69e8380dd7141c00104405dc8a00175044812208a76643,
0x4da966d92f4ad615cc880eead74d5b4f1d69e89124149224002103a6d6ad74d5b4f14075a1a9ea4c,
0x5e107001b65092f235f76cd778cecc23084749f55cd295a83b0f2ad9e8934ac006e8890fc8a90d07,
0x6d6cca01f520df65a811001f24a5d69e8380dd714ac0010c42111781100022a4341d2ba584310844,
0x7d5290eead24e7a0f03d5d0890003b0e9730ec0004489965f841dd990c444ae966d8854bd736cc84,
0x5d0830f1619e89152d498589092932829b12f8ca8e8be00259205f84ae966d9424bdf76ce33b35d2,
0x7c4388ce7a759d5594ca001b65092f0edb3b35f52f9754e03e74ead2f8006e83fab5d28ce097d25c,
0x4da7a7592b224000e0375c53600107b35b34bd3798c967c6ad5c439201574ac000f03d5d10700254,
0xab6162fa7b32a976d83b2f8007e046115793280041ecd6cd2f4dc962f80090c44224bea59f23283f,
0x4fd2b7ca547c52b00296a5c8f7e16c4ac004953c7c9d32f97551c3e7e2ada5db60ecbe001ba0fe48,
0x22df87dd409697974dd82088eab5774c8970fc007c9f14d94e9edd827e5a27c005d5580f9d3ab498,
0x940be001b398df79697976082239775713274c97ab88b000be7d5d6b35b34be636d92b0fc9fa5a97,
0xb349341e7b4ac001108bb35f541f214953c9ee3324dd3762ad5dc9775cbe5a9f321a5022c007d88e,
0x3a411225d90fe59205f83288b4adf575acd6cd2f98db627e96018004953c7c9d3a59b64bc3b6cead,
0x7643f2613323d79238824f93225c81001774fdd725c8f2f9790fc000e5d35c81100006c30eac14e8,
0xfc984cc8723d6b0fc007d5d6b327b6cc1120489a59f24d88b001b64cc3bab6ae274890004490eae,
0x8ec048643f0003fa59b6225d30453c54d56b31d96dc3d9ea4a858110004490dd92293c74c81abacd,
0x23e512040075c972f96a7cc8694044001b60ec3b00044a59b66dc3b5cead6d48374d555a9d1241f6,
0x22d2951df2045b3b31079ec9385a4a0fe437653c74eae0ee9611177261d82056b7d08794411001f7,
0x2ac8e209e257c44000440edd80fc8f5b88e2196a0fc005e56b238875b83f000815adf421e510ec00,
0x24000332038e88b001c979e5e97ebe08489002ccc71b3c75fa8d2368e5336482e23f1ea3d7979e65,
0x2093e4c9d76d62c0ec000ec3f762ae749334ec870ec0010c425e09f0008b629fa8d2368e42e2ae8f,
0x5ac440031cc75fa8d2368e5920bb1ea3c512a65eb127c05018a803f0003bb30446cd3323d797d88e,
0x72086001926385c985da1100079de29943f0012951c9027e430edb60fc445e08e2196a0ec0023c87,
0x640513868f218006498e171ddb0107001e579ec52f8002609cab49f001785808e5e5f7111e298a6b,
0x6292b6420152c002388257936001f79826b7066178af007461c012b0008641de5af6bab12077758a,
0x81e4676a6199021534004fc8650d365e48d52d9263a07919ddb02c108486001e5af6bab1207775c8,
0x209724f9b42314d794be78a5d98abd769c881d909aef162a066c4cd92e01485fa88236218006498e,
0x6299014464a3c860003b7d6cc6cc866d93323c4390d797d88e2093e4c9d76d62c0ec002188f5e48e,
0x8c49c896450a64ea8e23706ff5540090e81a00cd41c004fa2c335d7a048e00107796bdaeac481ddd,
0x5408e001b66d5525540092e2688e4ea283441c0023907554cd75e4b0122688e4e866820d08e0015a,
0x239f74ae669ae26235e22f940238005e5f6209726d03f78a5d9966bbc606b85b10748e556967c9f1,
0x56c007d6cc6cc8650c8e6498e53607919dd5cac0209c108579b072323800796bdaeac481ddd72190,
0x2429656e4a57d8a649fac7a3679e5f881e0640110031d80e3a630368f62057c006dd34111c978a62,
0x4d04478a62724440012951f1e7ea348d9e797c2e7828f68451979c10ec00c14ca0443b2392951df2,
0x140570c719989c3c53630dc9e450bdeed0748e0012951f1d7c89057e038e98c928349395ba4c70,
0xca4cd3f580a531cdc9e450bdeed07450000e093a8f88cd82aa358e6f60da3728c1b4a279140ca,
0x50ebd6cde568d8e535c8979dd7042197e6463f11b0723238c62168d56f0f63078140500030ec415b,
0xb3143775b3641a11693b31c8e4a14b235b72f9070ec002fe348e8a30d28f23800111f521a0791acc,
0x214009993bb920652c007dd2b99a6b8988d789402f8500030cc34506299269b0e0ede57d486af6ba,
0x8888c49e495a6158649a9de2c578bc785ac16a06980bc001e72fa5f216018c94b106429c4da29a8e,
0x5015c804dc1a6fa9cab02f2c556e8f06671272a3706fdbfc1d2f0000d0298ea7d0b95b0004190e80,
0x4ee0614000806266d9055015241104002329915f07700b85e258800bc2ff7055f001076d1b771dcb,
0x6ca2249e49a321f410006d90554963208bc001e5af6bab1207775c8629907f450214bc4116231e66,
0x41000908411015a6ca448c64589505001405707b3704190a430cc3593a3d1c29410c4203d3657a78,
0x268964cd6a00041038404ee835689672c8258e3185d6500043109334d95e259b25a6225880041078,
0x992c1c8cbc414330d64e09c31a3504631fd11e70a7d6590d62a59f2541f1998c75aaedbdc1d14000,
0x1465e88cda9082192abe72c409123191625044007d486b31436cc506498e53607919ddb01c10865f,
0x4098a64b1e0ec000ef053a011830e91412951c442418a64b1e7ea348d83f79e5f0ba4e4d1e0a3d90,
0xb11dd722609ac85705e241d40898dc8ca5f56e8fa8c19272439f09d7e933a14fb249281400051c44,
0xcc3593a378987b8d68f1c027bd81406c1caae7f7f4479f28d6d920a64a314000629927f5e5af6ba,
0x246af5e5639ddb02c1084850005081e46af4c77958e535ddb01c10865f982c1721e61050890940,
0xaeac4b1507775c89826b705e25022637069bc15b93aa31889c90a430d637275336faab058208d450,
0x4829928c50002f606e7c7ea852f12058c38caa963a4006d8fba59280e0bc000502348581d92794be,
0x6494d98207919c8214c70865f105082364290de6500330d64e8de8fa0c311140f3a61d87239a35b6,
0x63f1119b0fa10ca1ecdc8e9339f5159382e328003ab053a03b7d48650c50631907f5ddaeac0795c1,
0xaeac481dc862a606470e1688e4a08e001926394d81e46776bd214c7b0108645897042197d4072053,
0x9b88e002661430cc343b7d48650c8e2348581d8a64b0e794be3b6ba645dd31d9041c50000ca796bd,
0x965f80460d730506cecc7d48e3a83b1118a64b1e79e659b9c401800c330d0ec4462992c3b1e3b5e7,
0x97f217d021b554607609b72e422c7593841909343681100001008038aa2ec6f09c0f0ac10066e656,
0x97450001e77825f11000c76038e97e0da3d8803b0024a725d073a5e98b22709e2612d14f2e579c89,
0x9b1e24f1e797c219181152d377c1f496ae97dc11001b3044110003b882365edfa224001113c789da,
0xc76031723a9857e0d24e7693c4d0da909d9c5b17c617c5fd9f3d4110005061089929c9741ce97a62,
0x25ea8c64328004bd3798db63f9f485201b4ade96a06771ecb9023086ef238004a547045876048b,
0xa3ce90008e6e5d040a59a0a664ed3f10c9a275f4b30ca086be038409ed5a0e6ad02a960e0375308e,
0x9091d4e1d9239b3710e947214509466d9f4806e5044006e502966cc9b9f77d1282fee40865e19051,
0x1b37111c85142519b67d201b948e000118297b61dff8de3c140368e9fa6112539c3f79ce497e65,
0x8053f96ad2b7ae5755ec81af5be0647264e0be8218843a501e0c27204aab062c503040aa95a0e48e,
0xb8e6c84209519f481ade238008297b7fe378f0361ace739235909fa475d92392f4de636d8fe7d214,
0x3d411000506108e4f12578a6222648725478297b7e9ff8f08e0003f79e5f99538239292264a725ce,
0x4808e00303c13053a011959b9239876060ac752951d7e2264a735c29a610971eac5b17c617c5fd9f,
0x3a40061d8182b1d4a5475f88980e3a928361ee378f5d0735c2984d5939839a5da3cd144d17a455fe,
0x9697d4564e7b064bd4ea0012951c89929c9741ce98a6c6198078a094f25a519e797e0677246bb823,
0x97e654e0ea409048520e5e97d8092c480e093915044009ba6671104000ea8cd1c7b0ea0021483942,
0x1c197a61329c96f09ca093f2748e0001123850610e98297b7fe378f0361ace78e9fa4951d0fde7,
0x421080017f61719c691400108675883c908000f41b47e6b522459080015a55c883a80010039568e9,
0x76716c5c8e45108412337608e0020980a5a519d875606772464b27008ca7b257d790dbbd67d1924e,
0x819dc91aee08d2200263c89080020a5ed9b7fe378f0361ace78d63a7e9254743f79ce497e6590938,
0x51c89929c997a62705e24f1e797d084899b95d7a80e348e9df7e524755fc9ca700c88e0020996946,
0x771b3bfefdc001d58800c76038e8361ee3d4d0d5938da909d9c5b17c617c5fd9f3d5570019623929,
0x8c159c5650020948946bfe06918235c400589f7b56e908df4af937105c4b91650025a519f4b4ae5,
0x4ed2f3a9f46da01a5ee57c47f5307f0012951c89929c9989e24f1e797d575edfa8f171589657ded5,
0x62ab1fc00b3ec5190e9032aa5c800afae43a5e4b3c64146aaa3c0c3a800966bb08ebe10440b91c4,
0x6d9d875601b4ae5b79dc6cefd4ff000742fbbcea086565c9e4bd4647264ea086210e94078309c812,
0xd86b39e357e9254743f79ce497e65909387647f82542519b67d206806de1fc001fdf7c854296946,
0x6f11c0007f98d083a9e749489921c951e0a5edff7ea3c1fc0097e65471c43a8005960a5edff8de3c,
0x2be106429c4de93a8f368a904e5e4d17b7262682a4a5c800712606f1c1985650025d989c89826b,
0xa818a0012922700bfefd07578000641468f5d000471e24e13c79e5f41172320219797b19051a3d73,
0x71a9ea69f963000630129d49aaa09658e172564963000aaea00789d10eada500a63000a3eaa0509d,
0x8ea424d1051000e3a5f6569b2632238720193a986d8e02aa9a2dc00c02d20bd8a0b8e09f58c0984f,
0x2ddb3712ccb91f45ad287fe372fe3a0d8b7001564fd4b7d206b32c4790b75e1ff8de3c0d8e739235,
0x78a6222648725478297b7e9ff8f07f0025f995e24e13c2de0a55d292dc005ed74979c108646af972,
0x6060ac752951d7e2264a70a617693c55c11000506108ec0f04c14e81fdb995a595cdf72dde74f125,
0x8e8230765f7d1215401a2fc92bddb36f2e8bb04190a439e83509e3726c16a16ab6fc16000111fd87,
0x3c08ab579a510b6d96322c00b3ac0075f4bdc7f000c81d45c93a5e98540a3ea3b3ac0898cc22e35,
0x272a370421992c17d2f7bb41d22c0090a430d48b22c00c5b17c617c5fd9f3d48e001d69ea7824845,
0x9b502261ee3ab9ad880db35408b2fc8b000787664226c005015c1ecdc8e95b93a031c15022c41,
0x8eae6b615b9384e80db3a3c7054019068bf9e6a009eab11e8d6d9332749aa8ef7704219901dbb41a,
0x2ddc11fc007d09ab32c1104403a50556aae7d9b22596385c9592505002f7bb41d2dc008987b37235,
0x9087f6cdbcb32e67d03c88e0193928bb169024348e89c116ada8a03245bfa181a001604153b31c7f,
0x25ea8d5b22c002def77041db381a0001650c1a0580008423b387f0008b239fd9c01a501e01e264,
0xb02a30f4929e8160005c706d8981c8558001049cb043d9c1fd2389b502263708b171c1b626072105,
0x31c1a416421e1401ed008e93380cfb4856b0001647165998c706905908331e1408987b8ea0354156,
0x50ee60ba36501f93189b3fa9923a1c5cc000cc78a3d408987b8d6e6170aba8c8e431720011c59666,
0xbb172909d82717317143b9a2688e4e500348e8c626cfe0ba36239f98729905800a8c8b1d4348e8dc,
0x500dc41400171c1559439822688e4e799400d23a3f82e8f65194ce65ac000596b842134a01a6cdbc,
0xb0505bdc1db385c705565ad439822658223939e6500e023c3431a53a51b6058004143d908351e278,
0x5ac004726659505000c795d867988f00303c11b995a59c14e81fe5f991da059f71191c5966631c8d,
0x50eec60d3f84cdb1a0e09395c88c7826ef6239fd9c279268a606e37a82980da35051720019961a10,
0x5e9ea8388e5e0004ed3f84de495e091ea3a80e02541730007f97e647688f4156b7225e9885c705c4,
0x63a348e87b1e9404b5337e89f239d36300080e025418e002575e9d879242bb4358ddfe6300084257,
0x5cc005adc897a62b2dc1711835cd786325f991e676a573398e8e87b1e9605ac00780236307733a42,
0x761e490aed0d47837637939403647b8d5332b4630007733aed18e7d5ce3a80c6c540630007b1e960,
0x3bcf360c16001d87adf0909839a0dd939da365404cd1946400665c897acb705839a1da0746395d7a,
0x7603bc12174103329332710c3ee854a09218c0061d8182a07919dd05972b416b471055946346657,
0x7f48e26d401ed008e93380cfb4850c0006395d867b063000c7338f344ed060d403bdc1986261ee3a,
0xd4338f64e1c28f0b462052ab465b64cd032758ab9aa70e43a548630028da501002e70464000f670,
0xc11b995b053a0c7432f7b89c897acf7042197e6479cba2dd40776261ec698d63ab52031064290d21,
0x1884502294a9c9f0e96327c0090a439e8350ce4e24a780c462a9c4503d79a510b6d96303c0018f03,
0x3c9c106e827c874cdc6262a703c0027e7d0ba4e18870a9e942603a58d522089f000350ce4e9e031,
0x3c000cc2e9f49f002609a1c897acf0865f79cba50150898dc03ef72dc1d776ff03c000f6707f48e,
0x111e73225f8c80f0023a80d2103dc1979c8b883d9c1fd2389b500dc27ea3272429e83524a7854046,
0x7249227243a149e03c0031c8f97d860865e7208f00303c11b995a59c14e831c0f1ec34939404d223,
0x9c10c0011c415657886303c8fb42cb72186600ce17a5f991c179c1d502ce8987b8e9dd80d5f540ca,
0x501dd07626bfc630008f5e2cb72186600ce17a5f991bc63a348e9e71ed404b5e27eaf123993759fc,
0x79c7b32d6f46400721c49890c0010c6e5f495a5931df7b89c897a627042197e64711e279cb718ef7,
0x2575e9d57f270628008258e32e3a5c800431806f1c19856b001b97d2564ed24432e2bce102fe3a,
0x4b6207ea3618c0082a0791abd03c63465785ad3b4fd8a8258e8d23a1e97d7f1f99c150759fa2380f,
0x705be97aa3a7c6250d74032dabf1e72bc0095ad0b2dc8601c19841db38afa802a1a6a3032da79efc,
0x7fe378f0e71adfaa0acf475c871d80a7dbe18c00541fa8da3c8802e938af721c6b3ea8070af00180,
0xa8c740b97d9f4aa36298a784f261bea7caf001054ed3f826069c1d626a4318ccb8d63a80920258af,
0x7881d0565fbe9e75e0007fe378f03639c6b8d63a7eacf2fd1d4b5c80fde73925f90980581df271c1,
0x36a4e12cdd5f590002369f02e9384ba8d7d27242368d954d8c0012854206169fa8da3c472ce9f220,
0x6314089af092dc96300079e5faf9df631fa48590270caa8ef01d02e88e01a780a6faa56300090a71,
0x939214cea39c8626f89c90a43a7e773696a2492d4a069186abb3820080002fd7882461472ce789dd,
0x659c897a621d24e111e2502261a64b70943189bfaac4e08a35080007065e9858c8d23a7e8cb0d032,
0x8e86c2bc0071898a9d8c001c250dc76fe9faac4e8d47a4cc98908d93764e2bc0023e462bc2060183,
0xbc60667c00b3af0775920018060d967225e9884478940898dc1a4af92cce1de429f49c631334807a,
0x90e4b1dc31274ce5f6954cca59f2747e9d6a1550249b4002264b5fa882366c4006481db42f97891c,
0x6f97d94c4b8267c5e1f92bc00190ca9389c909909c55312cd95f5b7001b167c64329c91464e27242,
0x16a0980928080002bdc197a61721b40fde797c5e77e46af9b750d9f6422688e019389c02960a94e0,
0xfde73925f909805805e77e46271c16de61a8c2a3817d12caa13679a60d88704fbe6ab075beb3a53,
0x909804cc9c706a33817d12e0e9e653360630019b18c202bdff8de3c0d8e71ae358e9fab3d2d475c8,
0x50c5e640fe27133a8ce05f44b83a53360da9e4af001ff8de3c39c6b7eacf4b51d721e7391f03fa5f,
0x2940092dd050d923ec1dbc6fa7891d002a33282a50d9f6488f41c1d71efaac1e241c0079d027c25f,
0x18060cf12bc0097a6172186600af6c5072724290c9d4cd1d31c773159f5f451a54a543a7c485fa,
0x8d23a7e8349392d18869ac0a50025e98574b9ad3768630016b080af704634153b84c200006329463,
0x9c83c5a5672310700174b9943788a53155b0ba36371fa4b4c50024ea3c62066b09f0697e92d31400,
0x1ff8de3c39dfa4b51d001057de134ed0c6cef3bd2cc79db141de2988c57fc6b8dd0700140ba0dc,
0x7de134a1f16426278940ba2e63704190dd03e27202dd6a5a8502492246ad248005d0c5996e678990,
0x97c2124000385d040c90a3e4b4cd212ac498d42108ad4a83231040b2f28524000431b3b306370660,
0x752228162f8f9aa86c430025e98acfb11c178940370699c9d60f43c55090b98825a5f723660b7cba,
0x10643a3c199f043a59b64cc9d264820e56958ead254bc00152550842653e2640010c424d95e5a5b2,
0x3e28f0d23a2fc2e8d843a59b626533208392756958ead254430001904e5f3e000084c797ed4b895b,
0x909540d63d209b2a31279261f10c0070660839f784d28bc6e07c5e277540372722f246b7c4190e71,
0x938e0a6a538388b001b147492241c85d19010e61b4d92775da076ba502fa3702397e7222c3d0f09c,
0xe9637d8922d5ac6accd6ee44914e510c004cab939492002be106429c4da45d1029a9a2400088e1c,
0x4c0fe240c71fc2197a61b4dc888e0122e4e4ce510d0338ea426f1f784e9d0ba3d272f4b881e096a5,
0x240000ce427609ca641ea943a58df6248b56b1ab335bb91245394900010710c3f111e7409f097e65,
0xe9637d892232802d5bb6ac90002616f2e0242be1064290cdda69d2aa43a58df62488ca00b56edab,
0x1ae37240008993488e1c8064e6d8348e82e2fe368f6e27e425241c1086be1064290cdda69d2a86a9,
0x264007d88c2d6809b5ab6d6196ee50a85d124800431b3596cc7ddf4bd12824063b72d17041dbfdff,
0x2f1635e4840e8faab53a0e4bc001f623082a01552f000bd025265f623092a0155248005a5635e4fa,
0xb3dc8980927d099000252d66d8651b942157467aaa4093340058c996d48420c9a48e479ea1526400,
0x70421af88d1064290e7104e8f0d0de8e9300ba3d368a63928e6d933274bcb30997d88ca01556d4cd,
0x581b60d23a3802e8da3d335f7481f9a69d877e4290c333909daf8bc24acc7d0900026094ddf33400,
0xb12c5819c85d2e4086d388e0193833908e902aadab89d2480024099979c85d130b4e2688e1c8064e,
0x241052653b249f46dabdb120672174b913008601b4c900010c6cef3b31f4264004ed3f54df4b32bd,
0x7d2bdaea06776e157c1d264004155c4edf778a5d989f476974af55f8181db84920003f111e797e65,
0xbeb0031cbc0009978940372727583d21abdae9dd4aed357dc1982fd8181dc00990025d9891c5d1f7,
0x304822d6e618ee86b0e1704412324331e8f6ae809c413991bb21800ae886776d357dc1076fd21800,
0x2ea5fb7c212300024899bc5e2500dc9c9d62f0867de607065e985740759221800bd0860f169551f6,
0x740f000867225e98acfb11c178940570dc2f2720f43c5508c5a482b98e1a3c49b46ff074860008d,
0x3d7b7f420c0f046e656967053a043241b147486431b3b306364262705e2596dc7ddf4b81ddb46ff,
0xa026aac280003109e8da7c0910c00b98c8502e833235106422ac33a3c20001c16f26105800059e5,
0x163082c050017c620542322189d2e23000962dd78c8c001a95fd853b0860007c1c51e4d4d418c00,
0x8f64e7e683a3dbf10c2890a79760192307c24071a36996d8900011e4d621016d96085d24000715e3,
0x8924e0d02e8e89200092016e73254199c7c8ea0b846031b55124800b658217492002358e43608834,
0x909d8a64a87e67c240000d443a0dbf304000d02e8e8b5002368f5f90d642a65d82640024a2189d1e,
0x2668d6d8200024ea3ea30649c90a7c7e921870c13340017143870908754031a8d6d8992d64ea3cc1,
0x7958782a0791a701fe5f991d60f2ec075dac596931ebc1142021890978cd0d0b58d61d5013431a1c,
0x2400061edc1121d500d400270bdc3d240004316b6cf03c11b995a59b33053a016981f77d128b82ed,
0x90a430f61c10c9db81be4cc43001054ed5c84cf8002079c0904153b4fe130f58a5c8e5000c723c90,
0x276862f1cd274008d2369f02e0668f33400874cd8d43427400352dc8d6390d032939faa8e724849c,
0xca351385641c292d68b6fdc7aac430028fa8c192727441c007583d0f2e0550826c96949e4911a15,
0xc0f0481f053a18779444500437fe370d8358d6428749c2f2a32d68b73660b81f410c004844327672,
0x876350d8348de8fa8c9c9c4190565f10c001fe5f334437e843001054ecf884df4111992400023c90,
0x61c44502fa876350d03232e4ea8e724cc9c909d636681679cd27400966c02404391a0761c44502fa,
0x2078198766de57d2ba2740097a61b39c8075da10db961980275054ecf884c44664430008f91a07,
0x7589a90dda3e04461e0a5c98ac0f046e5f4967053a2cc215f73a440ab95a258826c96385c9592495,
0x97e64b05b91065990a43c8c339381a09c312696a4ce9f6d847a34bc001054ed3f84c9d91a701fe64,
0xa35b602533a64533364e94ce033400306429e49c09aa733400ae9e561e0a81c5c919439c07f31c8f,
0x8f64e0a03190a792718c20691026ad0e4925f188150e9961e35055d4f5010e400886278911e3a400,
0x170e550e70075d60f03dc5954bb4867dc4647260721e62eacf79556870cd318595021d8d4360d022,
0xf554b81c8b3cba06aed5a41d11482352dc8d6390d8340ca37939fa7fc1b48679870c11500082a07,
0x84ccd001e6738ed304332d636a2dfa3340093a8f0c0494c081a668d6d8c10004f11eab204007583c,
0xe40093a8f30430124aa4c133205b6a3430002429d0358dc1b41c00709306fdc7aace5000cd982e0,
0xc11b9965dac14e80e58779444500549c2720ca358744e158cdc001db24e541dd80c0332d636a2dfa,
0x20a5faf813106712080006cba9c6ed5a44107482b20820021d1385692ce5150001fcc723e5f99303,
0x303c11b9967053a08220800789da974c1001401508f000360d0328de8f9c83c0f554baae0722cf,
0x10dc1254bc0e64681d87794443048f8d4349388260183720cd4cccb95d9b7b039000d99089c630cd,
0x27098a94980019e5f4eb254007048f8d58060dc810c7a4cccd938dd9089c630820025766dec10c00,
0x260980024681d87110c13e14020a5e986ce7201d60186bea1d8d4951e9336f898908d93764e20800,
0x10cce1de422718c4cd201e8688d63a1386c8d8e57ea8b2f000979c860186254779089ca8ce04cdbe
]

private def ch_0_1 : List Nat := [
0x6710f78d594e5ef27000338779089c631334807a8e86c80a7d9a0db076ed1dc0079444306cb50207,
0x8de3d939da15ce9334314cca02b6358e6837e9c2486f687295270791f14101458608770017c62258,
0x1a1c6aa098000987058060dc8988bc61e0a81e70b42cb75b162187795d7a761e490a43ba81a0d4dd,
0x7f5dd08039959b9208774153b4fe136789d9c2d06289a8247a8ea02480962618070661b381d03c00,
0x64d99084c1b41403087b8d63a518bd29d2c0e40098d378260684e5a756707f5fc64c200000f5f984,
0x17b5f88e81dd626e700e5c4975da6f14060c7b3723a3ce035386c8f67d0d439001806f0ef98664,
0x6f2619902125800774397f6707554630a09b407f9926a6f0390025a8ce0920800808bd9aad008477,
0x39605847949630946755ee9c1967f5bc9757b23aa17889b0be3d5002d8e87b0e400b42ca71180,
0x478cd0002506e372f0006219d3c89c001d581a723a8dc79d40268003082f8f5460b63a754329c898,
0x9c864939d6c5b174509c3acf2374e98f67d0d49c00182668f03ac006885f3c15d668053740046916,
0x20400269b137069bcef2be41b2c8641464e9f2797e83148695204810018426af3bc9e7501b1372f9,
0x754729c872001bc97661992a1711e2084232609c774447aec9500258de3d7fc81678d2491d51ca72,
0x8de3d1b23a08cd00cac99c81b75a79c582993827ac069218795f188674ee0e4001e4f41f1701e400,
0x90005f188674ee204000e6075ed877f5e52058060dc47b25d98a65659da79ddd5007251924bb07d,
0x8eafa7fdfa3403289921a2672871c76fdd6ac29fc582a9380921a8d3d06f6b597ad8ec09194b2457,
0x7ae61a848f8d639260368f5fabe94e898d2678240018060dc47b2621c946490c28247d8de3d1b234,
0x5ed877f5e520424610726f1962bc240025da85c47889826af379db1be872001dd110c1ae940091bc,
0x8eabf1edda500af001c479a652700009072601c479a65090006f1df99072001962bc390003991a07,
0x9c2bf7f5da2394026cd2001d81ca422726082546755ee819f491a70af5fd7957b5f981828787758e,
0x9807780dec53877001876060a81ddd34a6a981e07125d76940b5a263b000826105198e8e9d57d07b,
0x85a761dc0030a09b426a9a42134800774c111140898775eedc7f4c29c146754770020a3487b8ea69,
0x976bc074c2bfcf3002bd1dcd250946755ee7d2703aa6a981fd79c23711c65ec8eac20a1a6ff4b603,
0x8d432268003b1e51de075edfd458ea981e7711b1476bc3ccc23054626877002098194645800711ec,
0x476ff1dc001dd7e611fd268d29c146754770020745987980c1111c4502bc30942519c6756b09c856,
0x9c63a3409a7ead6fc3e96683118980007791a074597b61cea981fd79dc47b25d26abc07584309b1,
0x26140b7226876358e5840d8328de3d7e9dd9c9ff486ba759d50f21cc594659086186c92f2790a64e,
0x91821b40c20be3d5182d8e9d59c1fd5ed7e2387b1b89b50024002074597b61d083a9fd79481789e7,
0x5f88e8289b63a3a0d87b8f5404b5da74cd3a8420001d209303c11b3c14e82bc776f25d98664a8498,
0x1701db4077001da74e61992a10846eb402400082092634dc20826067d246755eeaf670795fd61d81,
0x7dc1dbfc980024662a707d1b67f6bd5ed7e239e526d8177424571405632676243278e1b0aa308e64,
0xb55f7268007fc6b8dc6b001d8908358ddff2603f5613437a4e36098001b1501e29766541de6b1ae1,
0x7624250c29938d8268002609a475b1bf823bfed57dc980003f79e5f5613408cd88064e192cf1aeff,
0x61272370322609a0fd584d0d88064ec02fd1901db3c6bbfed57dc770011d6c540a2b0278a62995c9,
0x74b36faaf4fcb42bc0089a014d09a00300bf6d507498001d51de072757b61d9b775dc7f5e57d1b6,
0x775e5b186b2bdb1c0adfb544190a710ae5f994b3788982600006c2b8dc2b0003f79e5f26b00b5498,
0xc69403400605e5b1abd1ae072bdb1b542397e640770078ae1718baac13f2ecaf0024681c9d5ed87,
0x98035812bde55eebd81c0d001ddae87fb0664795da61d58320751724e57140a8c4190a431ec0d,
0x6d80d5f9847749daeac2919e508e6461ec1769583215c50041908cc8d4350ce37938ab7f8d9a6c0d,
0x4ea8048e4786e1f6aa3883de16c075001bc1ca619925c08433002634dd2f84c7796a57971f7965f4,
0x15a560a1176e5223000b6ee81064290c350ae378f67c7f8751d400b0ac707477001f40f1646e088,
0xa27916400af1c41d61d872350d8600d2378f64e7f8e92328da65b626000164310a2792307c1c535,
0xaf2c90747500098076bb2e8afb58751d4008761c8d436180348de4e7f81b1668da65b62bc0016431,
0x1fe647de591dc3c5903eab409a5df12014a1d4008ce5c7de591fe5f990777d2eb171431d6e2710ba,
0xbec7f991bcbb09c981f7964770f1640faad026977c480528b40025a519d5260001d5d57489cbee60,
0xa1a99a6091c214a288ec0003608a37a0c1b6fe9f0a0279e4cc001f12014a2f000500751d400755d2,
0x6ca68f298a65f9c214a2882600047a65fe8f0ec3b00093aa22d4348f4472669d39a9e264006fc47,
0xaec1d330003189928a1cb6cba09ae209800a65fec223ca60a27e54a288003323a80ceca7c2709a79,
0x48e470d42b8f5d187e7c8e21b09800b6ebb8721d8d41da64360d0228f64eaf08c3a48c001c42eabc,
0x97e641ddbc7d03cbaeec5905c0f9b850cbca5db6026ad2502650075838ccb888c2bee8104889093a,
0x91a7075b162189809a57619d57109c976fb6f07fbb02600303c11b3c17063a0b48ce5c7de591fd4d,
0x7c6972be720ca353508f9841db38ec0003c02564ab43e2bc001c89cb808c0018610c750018782a07,
0x8e8d4876e8aca420d63d0b6a16f01db82bb7126541d170024681c75c0f046cdf4c8659c14e823124,
0x45e079c1d5232e2bedc49747f6f2ec3b0001d703c11b37d321967053a08c491f1a5caf9ca700ca35,
0x876358e4360ca377e9ff06d219e61c0a64ea34314680091a707548cb8afb7125d1fdbcbb117000ec,
0xb251a9c9070ca358744e15ae8a808a1000c59ead7cded3fe80941b885e6f3fc000f0af59167222e8,
0x23e61076ce23c003fdbc97664a847f08e56b251a0963d9c8328d63a3502d3fc00b82ec7b07f08e56,
0x93827ac0bb18e5911a836fe9f0268d1c51e4d4f730c585c144608b81c4002bc3ea36aa18c63000d4,
0x6c15b2463002719e4400a64eb20639582d08a89abdbf18c006f2e0711ecaf3020761cb241b9e429,
0x231243fc8f8d6390d8328de3d7ea727fd217583cc596459c861f07197661992a1712607af0287063,
0x516127d94ea5c389eca05bab61081fa5042001b8a01f348e47854809ee971182f0002f0b63d0b400,
0x3521d1385623ee8a802da85bc07660b25c427107ac26a1008a7187f95ab2032ad0bd6185e6f7cd23,
0x71e9f1080097e646f2e0bb0cc18c00748ec420ea45e0720475c0f046cf053a063755ee9c8328d63a,
0xc0df4c8659c11b3c14e818c7f91a0723e358e4360ca377ea727fdd60f121590bca5caf02494a0dbf,
0xae9401094296898748ec45e7281c328d63a1d61d159b3b702da85bc981c471ab00980010a3395e5c,
0xc14e81008a0bd0b5842f00180981f41c4009ca703720761cc111140108005f9847f5dd099e530444,
0x1bc1c5c498a65af2b0a982d0746271a4eb26a95082956e429580a0bd7a60c578dc6a02800c0f04,
0x1d27b8806f071712b0b29c607542b240a6cd7a60c578dc6a02800ba00a02800992a11fc2db4080,
0x6f071712d6b29b30757a60ec92294271ab00b01c8dca0000571aa372280079469ae80a8ce577d00a,
0x7102d07660b39f784e5a5b1d2384b2aaaa02789e000a01c5e48ce577d0a0002642007f74a5c20000,
0x7f57b23a0a81e4626c24502263707b8d63a80d21028806f0a0ae81827a57619e4028006ced6b1c77,
0xc5d141d87e511483f45b68880002dcb541d060007740a261d58ce577d2136cdf7afc9d1dc0a00042,
0x96a5c7dec61ac18899b12693479db688e4e2d63d09480759d9862429eaa90d491b929e38c9100316,
0x37ce2812b8194008de3d1b5264a91837cac689599f9bd26000862ad0f9615d5b5210fa8a24721000,
0xb70a607674bfc0e7fe7503800b186b0609a6dab290a7437884c5b17450732602c2007eb8d484a865,
0x1cc6d4992a460df2b1765667e73c65001bc245d275672370328e9404d1e73624e19511509b68068e,
0x8f40e002720ca3a195d22525c9d42e8f5fe09699ab01e0b800a86b2908258de3d9d0de21316c5d14,
0xc0dfdc11b3c14e8b32cdb0de27132984c0eb46266c49a4d1b687223939427dec60b9d67565c2d480,
0xb603119219e0620d642aa6b20bc2f0025d789c4619b37d2d13aa2679d4019400aeabd81d7b20475,
0x7ee0b544730006d1f8f55447300140898dc1a6e89cab0a99fd7197b50a0a81c8e1ee468ead508656,
0x87898002002b8914c5412d894001db6f62d244005116d520fd200001cd7f6145817d414f61e40667,
0x398730001f04295066871cd7c6205226185660f206400261db6f6589021e260004e531779c096240,
0x615983c8940017c6205220094615983c852000360d6358e81280d2d370699f6b07186271c19ad2b6,
0x9049e001313f595276353447b2012d19203aaa7624c9d0021e2ba5b2740017cb19193916c9800182,
0x85fd5ee0a2386e274735b2ff1924e88c7300237275c327a3a80d2d898dcbfed59e046274001f0d1,
0x8d63a87a406f5c34d5414e4b63f6b06746980d2d278007a1db7793d27400160985053d16dde91a70,
0x2b141280b1280006f491802418fe212b0004d5414e4b63f6b06742a93a0a88cd8bfed59e04628000,
0x89cac6f5c34e5313f5c06760a1ed2d5be20bfed511a78360db93ab4190fc5d8730022b906002b000,
0x48603274005ec812040082a071b9434846480dfaaaa7623893274001cd7c6209d9609e0da378f4a0,
0x9382119301278002757b7f51d485fa8f27c06c98000732757b205fd160989c13d16c730020a27634,
0x75cb06bd0a46d1f865f601004000380dd4c524970dc00898dcbfed59e046280005edfd6c672c08d8,
0x8f4a04b56f8820321effb56762eeb0a99c618a4eaa42990837a583a585b801177a010a7cd2301000,
0xac2a680dc61892d50aa91aab407c3775c97584b06bd0d9429c83c04001777a50b4369c4f9120dc00,
0xc14e88ce69af1e7749ee2701d9a82f25073b249827a0a81c6e91a70086567f48e010360b0358ea42,
0xb56780e4460380080d2d3706927e4eac06202800029817940e195bc0e471c0f046cc3d7d1c498a65,
0x1d75592977a5f320e4f01c00796e27125d996ca6f1e70740a8e8a50d87b0d24e2394088cd8758c1,
0x2f0dc382b880174c0615513343d0017f654f50e0005052e1b604614910dc00324cf2002f0003e,
0x2b1c32025580065002576189c1a80078dc590065001d895db3106e81740087a587a1e34f55d40446,
0x9c1f79643c590bca5db602499288d829a791c400502263707b8ead61764227c650d637504677a185,
0x1183d7f44e9c2ab2d03c02c4759294289b6038005f18819446118001e0c626e42239d8105fd8cec1,
0xc0f046cf05c18e81c540898dc1ee358ead6ba05d90a4380c9f939c4c8c270d4318de3d98077b6c1c,
0x90818776e018c332ce71b242b0ac00062d10600082a0791afb039817747f97e646f1dabaeec1706a,
0x13e4ea395b958af971d20ac00bc82b0f5ddae83c59167222563142b002d1061bc7de600f4001748d,
0xac00502e8370699c82b995c4bcc3d776e0231bc0ce619724b23e35394220ac000adc498ab0b0c62,
0xade23065d98abc251bc07458b55f78ce69981ec272fec085f278215053d75afb8231699f1789d14,
0x8f6208854f0cc004e53d37c4f001bd76c3389c9182c808fcd68123d8e83611800b5c050cc00475b1,
0xa569807815a8abb8602e0963dc5abec5c5f451261b415001d62bf16b1b174504f0cc4689e29a8425,
0xce729ea740ca3a05407c581ec5dbd4504f01c0086084ab4be01c0700316c5e7ec641e00261a8413,
0x38c4ba68070013d498c0201663e4250002f132be9c441078001d87e200150025c749f07608c9085b,
0x3924208c41af8070003d89a238061c939b6190072d4348f63a0557f0782516ee02307faf84190a71,
0x397b61c75207037f5e5c11b3c14e80ac3f111e797e652531a3a9c47de59b8af3bc8077fc6b8debb,
0x9901e001348981561c75111e7995b37103d078001ee038e8150020a5ed877fd1d8dc3f39d3403800,
0x71265b0eb00f0279096710018001ddae88f0f1640f888aa9677488d970631fc250001e0fd81769e0,
0x94004d226370e10564e5ed871d7037f5fa8d23979469c11b39c8abc14e8b72e8a3c2d094180f48d,
0x8d1fa239d674c9d094005ec817f5fa6c63c1627c92ed506df7b26339a6607b09cbf85f0853dbec5b,
0x39434841e0602561d8181e46775da992fb1fc04001e5788c197662994946f1c90e5b3af01d09603,
0x1876060780e468d1fa5f88e054245000700001008038aa2ec6c06c53150440f0800d0980451807,
0x6358f684f104400759d39ceaa24c0f0020780e348e9fa0da3d5f88e35415759409d8d374c93aa80d,
0x3c0207211c692f13ca136b80f002634dc82819dcb2ac9074200020933a660780064589698ed06000,
0x12e5f722d46900c908f219c27576b001405001e23065d98a65610941901b34c0fc5b17450116f018,
0x94c6811450f0c64e9016634dc8281a4684ebd6b95c7d0f217a5f3ade601400705b93e25ea8d94,
0x3e30bc370ec3f1112f1297f1314c05002634dc82819f491a13c2d5cc370ec3f1117b1297f1379820,
0xc3f116f3129771371026001b3b708f309467d0ea06ec908c1d990250016b6e42400005776ba081b9,
0x90262531a045143c3196f25d990e9b45c46cda4650f26b8dd83a4b421c901400776ba0970bc370e,
0x598d09000644757125d995b3af01d06ec90940009426c2f0c09000354dc93a8f9c9d6c5818c5c05,
0x98d3784df4c2d9bc3020014006e70bc330dc3b0fc47127065ec4dc80980095a8f2d425000250910c,
0x80005ed7e2380f00143484077940d5ec817f5fa8da398f27c03d34874562ac05611ddae82409426,
0x2d4348f63511c2c13aab09c00c330d0900098d3784df45730bc330d03c20c3b0f64657c45e677e5f,
0x97c53798669f0307e8b5a2c27002461fe5f990537986606a7c9e5f47e8db94550719b635e4e28e90,
0x986fab381d0ac0064589720ed97acf7058fc448ac3c24c2c2781da6758429c8328d456138543947f,
0xc3c270018d63dc8978d9b3e7904c1b97c2d001c1986ce07461bea1ca34c41bd2862ca30b00087454,
0x1fd09a5609cc791a070ae358e4360c8cb0d23793a724ce8f7582d7042c979b67230bc4f0dc4b0e,
0x918dc1a4151ee358eb0cc2db9958c71fc9f97d916268f7225e2a2cf70414396872e98f28cf154014,
0x898dc1ee358e9e69f6ff27e4e0941d1c0aabde9d291b6a3427001dd306ba500203e0275ed7e03e07,
0x9c02798d377d027001b99582731d199982700191625c897a62b3dc10865f991e263d403e0663c48a,
0x5f0f56b8f0646577182c4fd5c78ab01a4558e52d7e82d001e677e5f0b0005ec0f81e46c31d6af70b,
0x4b5fa0b400645a6719d69c8dc3624e501e298ab00a82e00207af6707d1d6c2c39c5b0dc5f0e45319,
0x4dd2f84c2d2042e20916af6707d1d6c2c39c5b0d3c317c39ad450f23adc60b13f571e2ac06915639,
0x918c717a5697ed0b505803242574670bc009891c7218dbc4f084e06af5f43adad3c8ee5fc2e00263,
0xc40092efa7241d64833000c717a5667ed41905140e4e032424cc3143a950c4007b9003ee510c000,
0x500dc0c4000b9e2500f83727275b16047173c1c197a6145319721a43c9ae0ccc79599f6e4ca65031,
0xc5dc197a61453197217c644f50b8f0789a43e02f31ccab419207414000810c591061c8989d678a72,
0x7baaf5b0b2035845387b8e8bd09c0043016634160001461094c68277f5b10b43181e469c1d6c5811,
0x6cdd63af16c5d143c9ae7b94630afa17c963755d5a22778dc58222d0b40081e46086d030942519be,
0x6c00086d00ca729e5d6c59a8218790c4005096c6f8b2abc2f0030ec3c2e0018425226370f0b4672,
0xb824c2db30be09184c23aac9b70d48d6260d8d08dc1b0c6460ca729e5d6c59a8218f41f1a45c067,
0x6cd7bc2c2ec330d0bc005096c718b9ac02d00313634726f25d986647894009d7b205fd0b5ddc49eb,
0x6e24d0bc002081b711ec976626f02f610396cebc3ccc288e4e5b06406c00307115002d30acaaf207,
0xa227805e8e0bdca4250692527a321f034000bda0c1f081204a4e9235dcf60bc001143a47d6142a15,
0x5012d74c6e036038e96c9d8368de3d15e167fac9aee332716fbf8ad1a23295ab0bedc6189c736ea9,
0x71e4ebee5c04a693842929c9c9f6b6bf81f064108de95148580e05f0dd3d2ba1e778808c1c302800,
0x370d89392d191fa8db012d40a0017b81e469c00d0b626370690547b8d63a22ad5ac00ab272171862,
0x229469682d7b80a002caaf2076cc4303400610940e703044f1c11b375ac3af01d029fd6c6709ca07,
0x9c1b37f6d65fa2604000509463ec0d001e50501606d91625c497662995bc63c0a774c15000d076c9,
0xa446802eb102c0096a337f8150014e7e6339a9e4086fb0500083a330c09cbee6a1fc120030c75b0b,
0x400f7f42e9c024c2db3af2d60761d872358e6ce0d8608dc120549c538147e6bdb248a509c66dab0,
0x2eadb0500063f110b824c2df46daba7925a9708a7dd4d1fe5fb6d5c26b2b048007125d6f1da63f11,
0x4bcfb7f2707580f049be0502c5393f571f98e44d76aaf02c0096a57970157ddb65347f97e925721c,
0x6da8db5a1c0400068d8d75a707f57e1ee3a048726f261990270500098c1e63812001916240b98d37,
0x5407baf5f95f9f4c3b0b090100009c7125d989bc7698fc44d20414203dc60bab00902a93b0b1bdb3,
0x40003be10416680c0c7bb6d00740d0000b208103bc0d078ce3480b00014042634dc1e04a348e9e4,
0x43de3b9c120001e0355004a566e70b664107225ec45c10340031cbf8e93f32c120030cc340fc3b0f,
0x28c863a4120201a541203ec05000ba7df23b3c850a0596fe8da0db602408ad408000925f188961a7,
0xc4410c2db995a591fc5c97e64b61da898f85f86614dfd8761c8d6399c2790d8600d23d939d6a3f16,
0x8e6709e43608a3d28ce9480120200700005029876040781e467752d02c1603591625c897a627058f,
0x865f79d87606d881c0701c004153b84c0a0006614cfe90933764e093b1603e8f88c867f61c2aa35,
0x9c27931a1ca35b64cce036e4ea3cb788caa8d4e68f486088083a41202000029f040a5750db995a59,
0x6e6560840b00008611a126c08001dd111e0c465f990101985390b0b765b995a59c580f321fd50ed8,
0x702e070213f4153b381fc9c1d603da1c4410c2db99668f7dcaa8e5fa7e55001c0061c4379e5f,
0x645897225e989c163c0791a075ed87060437f4ed0fc4479e5f759d96e5849ca71370135828f38007,
0x6b9143c80b0030c75b0b9c9b995a590ca3a444bf5e00b001c163c39045b9959d91d271a3c1302000,
0x79e5f61094af80897a617218d52ddf3c00b409433f93322d9267c6132e3a480bf02c0002f16c5da4,
0x79e5f6109408c5e3c2ce4153b0285a9c2bd759f4c599a6b7173c9140340091a075ed87205fd79444,
0x6e656b00c7240120003f111e797d841789b4140f63a348e9fa5cd5062df9048005ed87205fd79444,
0x958c74fd055c8130030b65810c44140000a44c13001c197a617200d0480a44c120001260599775da,
0x995a1711d698e704580b0001601c0b07812635c89781361c4479e5f61039086566e40700013051b9,
0x489c71265349e7519817b9e478014af66a7d00b002634de1079014af5f4048005ed877f44479dec,
0x1bc98664085e0b4181610c2795e726d46af4ea03dee7d18e8d1fac2d50c35f9c38120018d02e07,
0x4c440540f68dfa0b1504fdf91e98b048007589b9c17e7f415001816103f26d7303d8b7e9f954013,
0xc5f0d4530e3c8eb719c44fc13541fa8e63c0704daac0b001f980a3404c0081c1298c1e8418e8d23a,
0x2c125ed87205fd7944479e5f9958425023178f0412094594251a70af5be7b9dc759f4b2716c2dad,
0x61fd3b43f111e7995d676642611c49c958370de93934368120008202e4681d1661e6379cea02c00,
0x8deab0da3513409001e50fc44af5586100932078a36cb2986493a7936009002037ea3404c005ed87,
0x561e43225c024006fa9f02581775e0991da560c8b425c0742c792ce4fec91269529a7c7e5507f8bb,
0x430b6ced6af21c0768d6d94222abb7de339a89c0140098d374be0e7180968414775e0991f476aba,
0x34e77aa89301c000140702d916241281e460540f7f67004d21318097125d995bc79d8f605e076b11,
0x6e663589fe02400c743b80e3a5f80f928368f4d501d3c74cd3a85da605e27266201c0055c9b765d3,
0x20006e5c17419602c0098c825c5227b18d02400918090226345808001916241810ced766712a425,
0x7265e989e24f1e797c08059c44218d64522014000202308656bb80b98d37025916265c3b5fe772ff,
0x3c864939ae8391562c0700001008038aa2ec6c06c5315010054a54701d7b61dfa8da3c141842264a,
0xfde797e65610944e00e1ace4909d9c581804717209df3c11441116826465094608ddcb25e4692f5,
0xa2edc1b1b325409001841ad1d3924279e5f995d906011209df411168264651823772c90200049450,
0xaea1d1584e0d420a8009060a175a7501c00208096358f7107dac14271809001eb6f0729854e394bd,
0x40200e2a8bb1b01b14c54040160a5ed87205ff8de3c0da358e9fa01de57f408110c17751d4b42b,
0x160a5ed877fe378f0368d5fa01c1614044098c1776567f52d0acf81584e31ea0060a175a7502000,
0x3c9ae7f40d02abe77cfe4093322ed36e40c652a34420e3827994cd8024000040200e2a8bb1b01804,
0x10058297b61c817fe3701c16021842531a0391d3924279dd997f1606011c5dc13c25e45319721a4,
0x7671606011c5dc13c25e451c8690f26b8094e174408ca6e40cb680100001008038aa2ec6c06c5315,
0x40200e2a8bb1b01b14c54040160a5ed87205ff8dc07021842511d392420fde7
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 857 71 0x800000000002ed00000000002fde000000000001ec02080080000000082000080080000000091898888009988800810013100888800080101310b21111110c8c4a00ae5cae400000000000000000000000000000000000030400000040000000000040004000000004000004040000126050037060f20000000000000000000000000000000000002003000000000000000000002200002000000000000000002300200117061000000000000000000000000000000008002020000202000020000202000200000002000002202002401059000801b111800040000322222acb2e000000004014d200000001256180410000202960000000020028200000000010001000013458d0601802048409880000100016eee20aaa810405510577ff373bb0115004105736b763bb8100204105b35775bbb808884402002003431c53011c31c70ccccdddddc111911116682d16410092eba4b26880b241feffffefffff000000000000000014500014004000100000040000000000000000000000000004108004000001004001001020101021040000104544748109714314505bb7733306755bf0315d9912414008011249000005433131018313139993199aa9a88a8d7775725335612001256524013561200035a0a001b9a9a89ffffe7f9f87f1ffcf
      ((Nat.shiftLeft 1 131, 0) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x63d9c09991661636659d5fa440018d6717d670005b1995998c6555f099983e17e914006b5885b244,
0x508713f8f75fda625648000bc3654691c006f9fe04246000ca58d9165c266355f5f4ae9140091245,
0x5de38925c2239ec5359e095ca0d4386ea480008e1959e23800594b02d8625a1c99240050d463ecbf,
0xd4386ea4a0019165de20998d6555f5f4ba9193b30d6191e48460dd1c4f78e495261a65fcfe4d9f0,
0x294b23fc0045cf23fc9d3c8002a4ac2bc73144f692c0049512270f23d851384a429545609a444800,
0x45d170011a3dcfd5fda64dc36279b906cfa7e53644c9f274f692c0092cff344d31cc513d917000a4,
0x4564c001176344f468fd5fda64dc9e0fdb906cfa7e53644c9f274f645c005f4ba92c4f654a912998,
0x8e2398e88e0024e3ed3a4f9be93c004cd376f64e0015f631901297e46a4d0011a3f5194ddb927d3e,
0x6cd47e4411d61a448003ed144f9b96f9368ed384edf0375772544f699955fded148d4449657088e,
0x5f4fe9413f4f8cd3ed614ddbd74934928c7940006e5be4e13b334c75864a74a50001376e53f7b48c,
0x94c006057d6342613ded2fcc62499e19652002398ea51001259324c0003f0d98d0fc0057d906517e,
0x3ec8e4f9b96f93b3749513c46635957b5f903452788d41fd1777cf220d6968c8e0013f6e5374e114,
0x7f81b238003f9367c177239376e5bd4f9348f4dd8f09513d95945ed7d2381486c682491a9c223800,
0x20ddf1c46f651170008e6057d634fe099984d9127c23b5de5294638238002e88e5fda6254dd4edbe,
0x7896968c7420cd477c7f238006459845d8d6564b1c41e3c9df5a5a320d1700024224d445cf25a5a3,
0x3154d67892095a67b57f238002391a3dcfd9317f605a64ddb92e81b7f93b375170998d6564b1c4f2,
0x7e57f035ed77c521fcd445c00940cd5848e6b1184016968d3e6e5c94dcfd4523b4da517c1778e14b,
0x3507f12a1774c1813c007c1175de528e24b0015f5998c924002e8830f9c04d0dd2544613da663595,
0x3f63b9444f6b24b52cc55359e24825699ed5fc4f002368e24b0024b4f0bf2544f699955fded09452,
0x2fcfd8ec9569a515fe4b7b4260958d6797d2ea4c6b1702a9c213c0052d4d3164c001164f9b94dd38,
0x5b2540014794e52001013f16c924b12dd365856968dc913db051d386e5164f84f0017b13d4650947,
0x95cff2b0af17657000d134c5d95c006e5f44f8096823d3ec6a8f238946560016c58e48954006b5b0,
0x5525939cd8174807b91e52080002581754569cbb8155196400290a55158269145000c832ca496000,
0x1461580c2d685324e5bb8117620000479ee5454e815bb5d9ee0019e74c6a534206c61c07df895c54,
0x92a564dcfb8edc34f9be9453492cdd119f9035df200257286a535b195c545525939cd8174557b87c,
0x2fcc62499e196388e63a8ee3c4ddb98f53e20000699ed794261498d654d45f5651fc4a2e9e3709e4,
0x46c306c4000a52c46c9e3c56a1459f4e4002017f605a6254dd4edbe7f81b200003f9367c17720095,
0x82849108ac474306c40047830344dc7b9547ad5a3c4e7289ee001396c4f15a85182939000a9278ac,
0x5798c630006359578c743516581e007b939661b10a52c46c9e3c4eb4756a1099f4e4006c4f13ad6a,
0x7b800709a953550679ba069b1002364e4893518c709a9801506e838115cf088437260e0153900165,
0x5916a2be3a0020a2a49e2b05a0c1a72ed085463a0020a27e05474308280022474636030016b630d4,
0x1cd025b8002a0a2409a72ec305460596400320af28a560016e408302b1547ad5a320e12896e0023a,
0x6c5506e9398003811545749cf10e033516e089c983805200006359578c7f6ae3a5ba0a95a592b030,
0x650dd1c5390011892080468f73f57f605a64ddb96f5d62e93e06dfe4ecdd0fdf17e5354d9ee709a9,
0x6608c699ed5fc8c0009523198374266357d82800468f73f5817b9376e4ba7093e20c84719df4ec6f,
0x230260958d6559e5f5651fc4a640ba7088377e461bd3b8e60a69a4b5fc6a3f9f44d93745cfb45c00,
0x6f9fe06e3a000262618d349815f4f88280045dac4013e6e5373f5148ec8c9442567a4b9308c00139,
0x59a5c000bd3013f6e5814e0fe96c00338de150ce0009052dcb968007262852e56000240799507800,
0x31dd01acf900240904f5000f53e511280a0001a2625a1601a2001c972c22974006419857c26654f4,
0x6f511001113f1386f5f44d0c723c6b6786b0013f4f5be4ecc723d9e1ac667d911001386f5f44d060,
0x97c00350b0518d4001b3886178a15297800300b192566654f814241001113f13f4edbe900004e134,
0x4e9b86fa604fd383f262001380521d87400402524f9b93f138984006fdc44ce600010056dbf6f133,
0x679f03d0b12ddee19a39584f78e25a8e000404fc5b2415c1362ddee7c1108e56192dc918a63001bf,
0x4e0146e93a3f9533697e215ad98c0098d3f50db96fa1b85d38051ba4e8fe4515336935318851147b,
0x3313c5a15268e0e562358e25c98d015b24192566654f82808d141a69086b3d6380013f50db96fa17,
0x98c009706b6b5015f93f6e4fe4e06b0016c90649599953e0a02345069a421acf51ac009896b6bcc9,
0xc4090c1f638029994005acc9332255192d5a2353ed357c26358c4864664000b77b9618e5c992c62,
0x78246618d3249a74de356dae996662ddeb10d5533a1b0a41c7de6400163121e286c0d065f199800,
0xc40b1b5ce09417679f80b94931a67001ad3d25b5ed814f57f698c7758939910043a218ba2f4b630,
0x51a6700ba12d7f140916ca1d56daf324cc8954b5192d725dc584a0908f599da00ba2a3693399c00,
0x68e675ad70324cc351ee59595140c720e688d4fb4413598df0440004b55576e680010043a2113485,
0x5a65e8384d699525fdaf6c95b98c006b1185496968e17214146e8da54e17001c79916c904b74f569,
0x442628e1434e8bc30a175b1ad3d11896d7b5fd2d75910000b12de174b55898dad3d17b5fdd685c00,
0x98c0085e5b3322856c4d699b25fe620015854a0e96c006bdb356c4d699b25fe170013f6e5be4e0fe,
0x2e8266357d98c00988f898e5b6bdb356c856c9e62e8266357d988003322856c856c9e62e8266357d,
0x7d0506346d6800f7c54d1d4da8692a04e1499c005fd777ce64000f8586637254b6bdb356c856c9e6,
0x3322856c4d699b25fe17001735614b839c9584a0908f5991b256e67870138921a53e6700085134ba,
0x36816002385c1168900085d6b6bcc9330d4595959a0832e887870138921a53e170026243a6385e67,
0x5a363e0a03d64205800308cc4e9c15899754d5e2ce380014b92e518ed4f4ce1a058136ea1c54c85,
0x580004cd3a6e110002401ad10404fc5b2414e1366f4b79816968e178d6246b0f3402385cd607254b,
0x3cc003a16b3cd005899165c2663595579668291a3f5815fda634836442472f13c4d63a7f53b4d0fc,
0x4cdbd0998d7f40d5800050d185ace858e55645e24e82663646580005b0cd329605cd706b0f340238,
0x32445105cf8304302e167314f01e1e5c0003ccf4406455ed3d581003ed6b325464d4e858e55645e2,
0x4789e474ee38c798900068e1c052170016364597788266355f0400d0317d7c5fd2e9e34d9351ecfe,
0x4551927d25000a92acaf98800378c82ae41002248e0de320bb28e240005a150ac8e000514291591b,
0x73263000f244c9e44c008da4b802390143f80d91731f11480b6b9eb890f24949e989135162400125,
0x2ec5599c003c9132a6623fcff00206891497ca63645981d04a3de240005205cf78303f80df101c0b,
0x2d4003c925988a92ad4534d250004a1499812800320bb3896a15e0969d519a4001545d2fa68000c8,
0x360e728cb50005a251ae95ca84098e7514c9b000370d12866b00236478297c2004d66a000a92acb5,
0x98a6b2b0be284b50005732c5a251ae95ca8285027a0c45326b000c132ca332c005152c158b59ae6c,
0x7a1e8000ac2fa0555ce238e62988006a20554605000798150d5742d5318e4bd296ae1505262000b5,
0x1fa571f8007a1454b0563b8e31e50d0a54c7dd9b0c1e80026215ce238c5a251ae1e6574362c5317a,
0x128f7494b57a2247f43f8b1459a47e168ac2f96481525000ee3c07e16a2c001364d624890006adae,
0x24d494fe46a3c149989448b92df25248b001815fda631dd60681b6783873dd210c2263595879e3,
0x3de030fdf101dcc02dae7acb53c8ff46515130443884c000b5494e2378562d4008e05a1514534525,
0x1dcfe8584510dcf1dc002cc8b519423f9815fda631dd60681b67838819d273c896555f10de312a1e,
0x2d4003c9151dc77001815f58d3fa5d8f14b9464b22c000e077516582ed6a545a71dc003b8d839d42,
0x469e6148b50004510dcf3fc0015c059758d035e277c73051ca01a1514cb253105145987981e6997f,
0x7c98467d4814400904c82ed464d4825a9f07f5d569cb58141b6997f469ed148b50005d7acb582cff,
0x89cf068457b4c8000b5514ee360e7519425a8fe5fc453fda6759cf82c1b4b206240f780d9198c51,
0x530794219f278496611d791493fdf28581714400679ca06845095ed2ac00144b52ad4539c5100026,
0x77c1e77c001595715cbb81508000fe8f1429451a92e5a128b92d4001447e4bc5a495eb95d64615a1,
0x1300044c9e3e89d27cf63d8001de4144d451dc0014525420cb379459a85100135209fd7e80d05d98,
0x3fda6759cf85a0b06ddf818903de030fd917f5f105d3601df27314902dae7ac513c8773d91546444,
0x6f5c04ed5030dc858570130c93a146130001048185c4c0f08b31c387495f3218d655e32acb55fc45,
0x67199099986757e1dc006fcc25ad733a051002338d4fb911ad3d101582455ed3d8f5bf629c74cdb8,
0x25839c900012f1648b38cb2310a122c0059d89685a216980069a66119f529cb974207708b0018f,
0x4d94a7f58e1d4c70e0c8635cf66c215f1a52d4008da4b4110f9457b8f63c7590c5fca10009a8c09a,
0x2916d26da74114a5ed6172dd6754202d4004bc590b0e37ed774110f5ed614edd67548b5fc20431cb,
0x7557f080fe72d423b8a469cbb529518c11d39c00566345052e842188654f2cca152630268b5388ee,
0x5c8fe3b94239c004b4de290563ba19508fe6057f698c70681b6783832206019e37de000c4fa001d6,
0x759d55fc82080fe379cb4d94252df03b9775152031c525f58d7b5d92241b01e01208003e9d639d7f,
0x3894f840824b4de3e8fe6057f698c706c383220678c58208004d9427c0ee015459758d31d7d3e800,
0x7f4fa0017d1d58d8425d014fa000b32e54f2258d8417d161e332c002408232ca32ecd8290a3000e7,
0x1bf44d46508bf3f9085fda68d495920f780d13000dd422352011300130179ae42000604fe4d8fa,
0x4958e0011391d104004c44c009393e4016b44d130012d56c5e818e006c10169d75c8006b9eb8e170,
0x5c8004edb88e9a64d17f3f99d0012d56c5e2fd105ca065141b041a675d7f168fe3c1425c8006b9eb,
0x79ab7c01a678060161977d1a4611291c4c441120012d4c12a2f1df000c70e1d23218d57d1363972,
0x2fa053855a77c00514299a91d59079689df000c93a1463a0006057d635943f8269759857d36509ed,
0x15618160c51a9f48e81b815e800235400805947f6ad46509c64bc5a2fcfe5fc456981b255b1801df,
0x57de36397295cd43a24e4dd3e77e2f4b5306acbf1fd0e8c0317a0297dc1b041d744800354e15685d,
0x3fe0b0007f219957a0008c0310a5f07dd3606da63f97f77c005a5014f59d448c70e0ab748c863595,
0x91a65fde59013f4056921da331c858780009824699ed5fe16000050adf0881363f0fe6758131c38,
0x439b15fcf85ed618b1c98b000699b1255b1000fe7953606c23679f99303679e2c0015b554b089000,
0x8e9bc4e8fa0013e4c1ab6ba1e635958b1815f4f88b00078d69599a37a8ba21483891bc938bf70884,
0xa6380999578d667a8ce5564100191799638e000604fe3e1365857d635f03e8266453358de67b55b,
0x4d01331e3856d8a54dc5935e3099917b5638e0005a43e68e4d002388301c8e0006f10956dae8c09a,
0x5254b7a9552ccce535a04b1450a5fb0b0e219d4a34585550d1000fe3e1367c2414e9b87063a7fa0d,
0x925a3725ea2e955138ce2b4297c1f74d8683f2288801e10dd334400405e36742697424660c76cd7e,
0x3d577991363f19d31c4e67a41562198380810dfb74d49079b38e0008a2200784374e410016134569,
0x5254b7edf207d985f81d7a9cd01004002385fda68e81b4e9bc4255b5adae8c09a344f42816968e42,
0x34550720d1000c80e1cd001a385c14205b39590e074003d0a05a5a390a17051ab3d4816ce285dd0e,
0x7001434400405e34f59d09824645ab31d63344895adc78181b22400439b38863026a5606e38735ba,
0x554ce0a5f34d8fc4f6418e1f60ac0886489001bd7001d9880006c1c0661b064005ac816f21c4cdbd,
0x6801d6e81e08d9882dd386419019f70740022569925a3725ea2e84e678d143a3026a624ce5f6b9bc,
0x7241d82e566cc1d0001e08e5c74cba2b56c4064110c2b83a0b001eb63955378ad77cad001b997a65,
0x168be380ac814316814d01a195620b55e5d654e35914c66e38001f77ec0902400014077de0b001a3,
0x789635c00006e386cc24079906625c2b5747bddf260de7a45a8c8be2b205574ad00149024293792f,
0x75694059d31cad6e621995a00901e6359897170065d31142583c06021f6074007ddf10a40d37970,
0x1a192b4008e81d71dbc6281b4cdbd7015081a627203177df13791258d91788266340d0740056dae,
0x71dbc6281b4cc417015081a627205e77d69830de5c87b07400404fc5a64968d36724ba7cc051399e,
0x8e8c70750e4256b4cc41701c762a6206d505a6067205e0e20c7487b57d8e28c1d0023026a310756b,
0x1bf2f12d8d5601ec00076353ed005804c6fd6c5a5333a262074008ba2f4b4bc3252a224ad4f59d,
0x4cdbd70149010146ac09010005ed617581d1ed3a441c18e93d404fc2b6494a8ba3ce4d629c554c1d,
0x4f59d8ea4731d3a1399e346414010e4a80456d586ba0e86443021d37ec1e525b30100071dbc6281b,
0x6040432a455b0f4010005fda6010c33356c4053d674040001d3d0a05b16968e423a0f55de644d8fc,
0x875ba54c5c6dc89002533f1164e1b94f81d000096b6545b2401acb102400604ae9717e0240005a54,
0x2b45c875f41b06a680ad001b75359e680251b4697d1ce4e0333f0e14fc297d8ad0013e4e9b936814,
0x946902dce1a400368844389a8c0ad770d17d21d0b99e680251a40b738ad0006a1b5a0344004b4bf,
0x18c060a59e384250cdce018007edfc1b516000690b82d38cef0a85755ca4724be8140f1a400679a0,
0x6f2225600a0b5d138c2a1a400918892b64e4a9bc426228615b26a30560d46dc7f526201a5dc4b516,
0x282423d4064f4fc4e1b97d13e0406d681f11d6111a50e42484938da0180026a30344da3424e4a85f,
0x42d3a254bf1a4006b6545b2401ad476c8b75a5a30762e8bd306ac4d215a675cc712c911418d65472,
0x7edfc17c0b7446d000e15685d814be2b4007a5ef25489000bf42095160d481cc55794d7a46d00109,
0x2de660c0312fce03c12a4b0a560a18690561b40084a1b82c171206d4e9bc56cd41fd5e225492b429,
0x31e2f4c1ab6b8936784d0901e63595641983d10178dd35ed3d4fdb96f819759374b46926a301b443,
0x569486145f000050a5cb2b4195c8000c0313a4e03c0a52940030ccd4ed6c40570002401ad470762e,
0x4ed7217da07dc1b065f674dcb1a8450942a38e0f0b4450003002c3101dd13805f4b056515fb394dc,
0x6f15b560b61fd55791ea0197f1b5dd4b5701156968e2008dd3064432b4fc0a5367cc5f000f440561,
0x1fd55880187752d5c1700013e4e9be608006f1588922079018991f33d40572561282425c0008e93a,
0x7740083a18061f30a4e19a1b20024e4aa1817d3d404fc5b1362dd6968c8508e5474d826f15b560d4,
0x6c8583154d775f37f17f3e1e45ed615555479dc98c82a5e8d762d486c8005dc053d5c9584f828242,
0x8c9dd0ac2a789fb35c74520e5568736a9854b07400257420313507f6c9b2000f828264908f577c00,
0x35c004f5013f16c5a5a34d88508c8367a5474ddf5ed61755c9931b27aa24709a92106a061e783871,
0x7717b0c4f8281f7909773d4d7000d7420312b5f70a4d70022c7aa247086a7d829774d586053154af,
0x3ad4562c0068dc908dd3064ad7c57619061035bd62cc4539516ecc40016968c2320d9e74c1935dd5,
0x891f07082e535ec58e57550c4081d30960f069b94ddbc50d8b14e151f1214a17a2749c6ec7c000d5,
0x1561801458725cb9758d3154d271a675c201c5e72740007a3a6617227000755d87586f5fcfe79136,
0x1bc000c5a0275f07dd363f97f605a60901e06d90661f60646a72cc570a4c5cd5e2248900029354e1,
0x114005fd81698c707a3a66045114002fc5e2c1e81be3022489001034393e6e5be4dc6975c711bd94,
0xc5a02c07c1fc7c0013f4e1b9224002264e4a982861096f23056d582c0453f9367c09c7953f4e1b9,
0x115d65fcfe4d9f05dc897942407a3a63595641989717d2e87c1a64e508bf48095114008c1702fc5e,
0xb4820009c4250e50852480c4001917b5632740050d3a47e0d2049c0023a4ea0671c1b1f0004c1ab,
0x8542d3a4e3168e7294002060d4e9bc819c74cd42700109895078820720a56816373c820945a854e9,
0x97c1f50df80b0de3b945208004e9bc819c797dc050810989f2541e20801f720a56816372dcf52c25,
0x3f92a56c5e4d98a7c1771f1a67949d0998d5f4c7928c48c149209d50a4de3805a20800208a56e20d,
0x5a448dc8703a3700093c16010c9131434e91a8e8522755e0010046143294008bc450580491cc9,
0x44e3a06c952c0ad3dde86ad454b18c709b181da9541ba8da029a8294751b370903615a54442610ad,
0x5eca0908aa000f44057b5859d20a352955e2f0bf94a559408050cfb509376e5bd3f97f605a6758c7,
0x945c994a3b23142370008e8951a4f74ddb96303f06dc27e5363f0fe6757f6060731c1f660aa5f939,
0x2a8008d64b8d8f52aa5451c1d2a8003717f69a3a1a5376e53e401e82aa1c2a8003f8f85ed619244f,
0x4c1ab6b95b70888439034f9b96f9371a50b699d711871634157e5363f8065fc46000aa4c1ab1bde8,
0x2a8005a5a32a8b011888984dc950460016b221c22200043a614f9b96f9371a50b698985fded37000,
0x5fddf7b5610959e7264c400003f04f4d8f877c0644c0011a364f4f513cf82824237000334b79006b,
0x5fda6254fd3dd376e58c6c4dc000fe3e17b9251750d423ed39001006b13e50db94dcfd4509569936,
0x5f4ba35cd70017f605a68e82407998970ba35d39000887a0b03f4008d4dc44d3d94a54400882c139,
0x240215386e4c78798d5f539001393f8f8924d7900854e1b931e1e6357d35c00796166363a07998,
0x1a5a67957f1180026a308c4d74f4fc4d9df925398598d6557d2e874699e55fc7400095079901d074,
0x724720dd0e75c950782306d9e74de47e5f1932241a1a988018118001d0464393d4f9b96f8fc4dd38,
0x5a5a3118092c4f892409000dc8ba2f4c1ab6b8fd11a5401a401ac853f8f831d364e1b9584876353e,
0x54db7420341e9e086c56060ed7382b1d00056d583986c0006c1a9a01a000708c5560460023e8fcaa,
0x158743b5750add10d0333c4740005e160e6160001d1b77d9080a5e01d0006e814031ca83c2e35c00,
0x219a6861d7564461b0587807443a364f9b9471373700026a301a1f44dcd76f1534f9be4ed0a26cec,
0x655e076c24219a61785812cb0861071bd2b26a3026ceb3c455578002c4d632966559954ad1109824,
0x155ac0008531cda21d8d1a17d41c9b5dceb7ec286a80059956655db8588720cc75c8002dd6692556,
0x214e18590877172001816a9078598d5f58b0018b51455384e1000eb6b055420d3780536c8003acf1,
0x770182584b6981800107430720dd364e1b975d3e06c1e08dbc7e5d36c418060005c9b226d8b31c83,
0x635b0858180009a8c1726c08531cda21d8d655666c89b061b75359e6802369831085dc060004215b,
0x26338ba345062f4c1ab6b8dc4b95e5a55968e0e860fd4ac18439038d93e6e5be4dc69471d74e071,
0x2b6572a0a9289022402956a592380023880200008d1414ba4b8d90447d7b8e486635d81c4690016c,
0x5a9324759f1088e0016e514a80011e46c9e278000a4302ee052b154288003225d8380501400655e3,
0x6e076a5f1541ba0e1d23fc0578c8e3c8f64551927c44108d801400239eb63890288a8478d846c9e,
0x8e53d2965267655336489416180cd4631c22014650dbc71a004dc3f508a16e5bd431815fda631c95,
0x5193d9496968e540fd7b94649585c9230d42210e4f9b94dd1c8ec0500107908a00fc003d1016b57b,
0x2e842001df3e1355fda642c95108005ed7d754ba20c3f002338fa359123f92e363d4055b01844caa,
0x8fa448fc092a9464b56968c426c006900853f8da4e1b92113e43809000425ee497543f6348385887,
0x771376e45e4f8d4439e810800109075fc4d69842002498e57b2ddd87556968c716348321cba10800,
0x76c4400042665669259564c246997f108004b84233616635955a5a35983f41d815fda62e89520d0b,
0x2553e75d0e1c58d218090004d699d712c442dd69565a3860854acba36887634841c5032300059956,
0x108691dc42001876c1412253f6e51c4dc420016c0263492e36109886c1414b88c41d0c482394e1b9,
0x6357d78c5e1b52d2c06f7a06d001d8758715fd06794951b400224fe6057f6986d1a4008d15c8d90f,
0x108008ba2f4c09a4b5ae11409000054c1ab6b80910a3e9123f3d1016b57b1a46d09a166456301400,
0x58d910998d5f5e310a2e8bd3026831025ae68045755d65fcfe4d9f0194c5189c972c201b4008d655,
0x114008ba2f4c09a6adae8598d5f5e30c50802445681d65fcfe79536079f0971e4194d47095511400,
0x221173506d000f4405ad4f57b1a59d30d611b4458d6502014650cfb4dd426e4fe5fda66c4955bcf7,
0x4c12d6ad9d8581e08d9831dd320c19771f70c419002495ec6d4c12d6ac3f636161b4008d5134013d,
0x7d42367865064000641d1a5306acfc4d93977c190006d3e0a077d815fda6909364d4f53f1145dd3d,
0x6790c195364e1f5114008fa448fc455b0182a9465a5a3065b00181d900fe4c1ab4d938214da1a1f4,
0x699d77d04b4e00d7710a0c4477c46d002492dd69565a3860854adb22e8da26c87634681c9d713423,
0x1119578024699081604b861074adac26c4500169565a3860854acda31c6821d8d655666c89b41c4d,
0x681b79306f0006d566184adb26b156421e01b4002dd5678108162184adac1b400060451b4b759956,
0x74c9321800699d71c8ba23dcf030386e80c00024219d78b5b504d4b8acc556cd76f153218000c508,
0x1bda075db78ace68480d534137c5c28b40f5a1c903c00565618484372c6f781562198d03096078ba,
0x7a1211bc00621b05052e1146d26d0f4113f225b96f90c4dd3b8a4862dd5f55990651e00783142058,
0x728211bc002186556dc221800154532bc8c000e135065555c221800679ca0947e001081fa573506e,
0x5edd6761d55fd0c4d8897c2163358d655595857d1c6468613b31d4592a677495f1bde0230d52199e,
0x5b5595a5a359a180fd2b41d8b31d7f699451399e99da25318561094114001dd414b86d26d0f4113d,
0x8ce2e8bd30269ab6ba305700f1bc45666495999564c246997f014005052e1146d858cd6359526d40,
0x7a8097597f791e5078090025c0797e3f9e54446b11400565413981900244665595c4e603c0001419,
0x4d93977c09002166546f791e507886001815fda62e81e661701bc00490f44f4695ed61676166357d,
0x230450248651c09001b06b4069016968cf81ac85790c707887635d71c88c000450256968c861a4fc,
0x2695b560b67a1550256c5723e6b4f4406448fc4558d911a4266546f791e50780f0000f0663e8fcaa,
0x17c42000bf375462380093c42108008cd5c6b930064000164f939824aa2e8bd306adae425bc86230,
0x3d1015ed63645974f4690998d6555f6757d2e8428ba2f4c1ab6b88e939824a9098609a8c06f7941e,
0x4e4f817c00939824a9096f21826a3056d5835155024861fd951a61e6e4fc4e0090016c0663e8fdad,
0x5f5d67608e5fcfe4d9346f5fd03409000f43e1df60536238fc6753d1a40090069239013f1815a5a3,
0x21d8d1c9d708d9e1164e6f15b554d4018002fcc62110e1a8657d44500045024bf4b45f8598d1a57b,
0x6781b6e4654de4b8ee51018008ba2f4c1ab6b8096c1ad0188c9016968cf83f86b215364e1b931d3e,
0x8fa3f2a8068d64f2fcc65181d950695ed6113e504f59d2008e6057d634fe46826101367b5f97c092,
0x2365dc9a8c11626c283ac1d000cd8598d566184ac8e6057d41e365dd7926a307f09b0a0eb02400,
0x432368dd7526a308c63926e323c07315cf13b4340add113c004ac8e6041d431072257d6350f21c1d,
0x8c09b17cf0344696f1374d5f51a8004f13e7d86900057174ed3c42b0d1d117c0057d90651975f97d,
0x907618564b71b1567806a1bc8e4444f431045fc4d6984f0018141d5f5f5941bc008d9775d49a,
0x1048d89a8c09b3c0571743017da03b4f118065534696d5bc2204168c3c88c570004412c4d69844,
0x1954d4dc696ddbc56c730015f641940787275c6a0023626a3026cf00c05f68060195f41a5376f05f,
0x7806a1ce3641d04110730007341cd10c9a01954d1a5b756dbc4dd357d473000442590434432681f4,
0x36c554a4865b5858214e21800498d35399b61564218008d9045a5a32110e4f9b94dd384708000156,
0x51c06f1f156c0b8adb704d4d67a260954b7388c0013e6e5374e00d050d77010a54c476ddf156c30,
0x23d5b718925b4d349d645459b040006160954492001ac6dd6d52d853954a23c004293f11db94dc0d,
0x10741096245a6141696359568dd712c847708623136225386e445679a00402502c30738db15529,
0x350800009b3ac281551634c65680530c9e0140002009a8c01026ceb0a055458d3195a014c3278010,
0x21d0f2253f11db94dc158a5f12106729a58304552180036e086154e210003ac5514cd314c0056d55,
0x114007808014d405b48643136225386e50f4f8875a5a31159e770236982114c002589175dcb1c98d,
0x55f10c0db1552923d5b2116d498d35395d6680c00136225386e50f4f8875a58d68c456787208dd7,
0x2fcc604161032361151c429376e53f0300026a30140531150c428962453f11db972d370318d65229,
0x1582b3b433000340ccf10740003cbf3192d1cc4f6059304000664b12dd414b80f566184ad2a0748e,
0x26c1d744331b4bf318d1195fb0a2185642b0a0004ac283ac280002b0a8ed0ac004b4d63b12b86159,
0xd1e00d00021d666544500032345a01954d1a5b756dbc4dd357d4340006f5d579605a08d99326a30,
0x4e1f13c00699d77d0744dcd70998d70dbc1c53e54dbe489b74ec881707a8561f04c47000bf3192d,
0x4edc313db73c4b054d5a1fe0f4885b8c8b26257a13c001704f13c003f423679b5534500020f8547a,
0x4b060861591b046158ed11c24079956405068c4f6f1c64dd3b491e80f0b086841040004f9b96f937,
0x719374ed247a03c2c21a104280006a04028620454123626a308c49b074341b52d0ccd63b1d14452b,
0x57d906501e75df41c5378e5bc8dd3e6f90f4ec050010411c9b0901e14195641a33b12c1584f3b5bc,
0x152d78058375110610a17c24079956416657c57014004fd3b6f818000bf0146816018301e044428,
0x5d49a8c09b0742b74418001880a1114ac188610a11a3626a308c405014003008e03c28002185646c,
0x5939824a9bc861591b00500010014181de495999564c266617e014000a1114ac188610a56636,
0x3000665881de495999564c266617e03000065306adae0315601547620779256665593099985f805,
0x8cd41060008fa3f3d1010580450e453f946508c96f174040000040360d860316c63d8758d9167026,
0x66d215216b7c9bc4cc33000193d163645970998d57d7d2b84203c28000183d01051e451080f04000,
0x8640a028006f5fd03434001ae7692d324c426a308c429379254bc5a790be380ac2606e8c92322849
]

private def ch_1_1 : List Nat := [
0x4f57b4d97d2e99d789f078e4a91cc3919771f93a584344cd096f0fb8ba2f4a83356daf3314b561cc,
0x5dde17ec54524ea629550f00058e455ed2e768330023e8fcf4404160116364597914fe0998d6555f,
0x151553a8420012a0f0ae37d796812d7845433cea5558a535497f17619189690ef55c2f8643c0012e,
0x402802a338ba34571ae8bd310cd048d89a8c09b3b82c4bc42559e14b92d37c0a0003c2f1bf4b5e1,
0x1f41468e15164b2625a559c460010443d636453b6e0994d10c0cc003b8ea150280012e4b4df04000,
0xcc004e9104f1b87060d7123a4d15304df8499c58301f6443d05011695ca19047001bc491336f5c0,
0xbd37cae4ac338d89a8c09b3b8280b12f1515533dbf525fb5d8476f1334d5b86f5fd4ec1565446,
0x198b43bd5916619118006f1c749d244cd356f5c07f41454015655c81187d1e6152e0ef5e1a00bc15,
0x6e1c04ed5030d5918e19740590bcef054004e9104f1b87060d7123a54c137e1c58301f64414045ca,
0x5f1dc64905529cb081a67e81a07dd489c70118008d89a8c14926cee0a02c4bc5409dfb119bc05533,
0x3896d291a72ed518103b4354a521cb7c81f05e27832131d843430460012f1505922cb22e1a516980,
0x12015001b8835fe04c1c8301c001bc71d334d5b86f5c04ec14541a330dc8565618661053cb3118ee,
0x33046000154110f58d914f5da0998d0713b4e8c36f23d119594cc9a8411f92d4f944cc8f0414320c,
0x68c464392426a305253b0a1f230c9b5016d56504865636441f05e27830a71d9a243097118005ad68,
0x864475347e1c0c70e499431360ddf90dc002e4d02ce5a29d89685805f1238c847001b86f5c04e814,
0x471049463b0dc000a1405b4378d89b8c0370010443d636453d768260718d4e93b424c38c23156561,
0x84c383fc76430380023647e4b4110f2725158d914263d8f0414320c1203900155119330dc9a8da4b,
0x3bcb82c82f68067740460010443d636453d0713a4edbc30d336f5c0565617c8145401f05dc889e0c,
0x7060d54c81119288643d5652630d34054004cd106e1bd7001454046866155648130d244ec4700059,
0x6453d4ec1c028008d89a8c02826c270012a0dc153243926a305243826cee0a05409c476f1c44e9b8,
0xd8361a430316c029ad8ce2e8d019570186ba2f4c5b46d810785560cc156fcd95552b09d0443d63,
0x5016d29da209c005ed610fd8d76a16589b395903064004110f5ed3d4edd68e81c5fded0540000402,
0x558155a5a38381941d815fcba349de20c4e26026635dc494273b89a4390342d3c1e0364d5f904000,
0x940b7380b000106ba18564cd1b0056fc10001314c1b0328cd3a0102f1bf308d95645156de155619,
0x2dd4f5a56196dc94254b0cc001104d698b73508012d6968de076e5b21565438c73694b2454d679a0,
0x1a95f6419465de0300dd234124f5d7035f17e4314d509034000cc0b2c4c01140b0010c41d3892611,
0x15ab2f1bf3092d56d586bc0b4110f2253f6e50c849528940d2dd6110dcb52d1f92dee8e40b00156,
0x1b00d4fd0a4e1bd98010001be71d3a034000412b0253102dae02c006c0ca91c0f4c1ab0240900131,
0x6e0b50cc0068e0e85081049bc97dbd702100514f8a0310015244228711c50501200131015ae86159,
0xc5694110f5ed3d7597f430334e89c6e20d8e9494d09d0981f635f85f40831c7e92808001bc72133,
0x8401453e280cc004110f5ed614f5d65fc1c4e9bc4cdc0989500cc310023a0709d070001715b6280d,
0xc1856854a164e20d800679a20b4360018a034315a5a383a14204336f13a049c154c31001336f5c0,
0x268330010443c1547d7b5849a8c1d6754285fd405b50c0d82168c2072d4b2cd4d681ca928c75f5d9,
0x6057f698ba349de08c9809c282690e42d1008c000d96968c33065076057f2e8d27784e2602742c28,
0x26a30759d50a17f5016d09d4529d0c085a3339896853608178681f072c2e188b3020005a5a306507,
0x2d2a041b0328cd4b959862194c0e8021e1558315ad550cdb38598d08d0443c1547d7b5857d4f4c7,
0x7221505d9153c11391ca0bc10001b0328cd4b977566184c0e83b92f0b1fb5258a56de10f15602c00,
0x413a441b8835c404c814e2234a1260ec3a0f4c1044006f1244cdb86f5c0104817c9385401487e23,
0x68c147022a4cc1100010045a34e910705c454c14714100015a174f00c9a01994d3bd4c191a804c00,
0x89a3051ba700854cdbc8a95304c004b9e0160133c41059845654f0098240c1a0739f43e46653422,
0x5253f7ec1104c10324f14b55a78058174f00c9a0534e9530646a00b00166115953002609111739f4,
0x14004c4056b9bf3095b562184adac014004a80b4c4056adae8601d5642b2dc6c745566280d5d460,
0x56c08002338ba348bc088d89a8c09b02c056c0ca334094b9594ae184c1bf3a0ee56c2c4bde110956,
0x3394502c008d560024006fc080200003c0601800364e8144041ecf83f9346e13b406495a4f368c19,
0x57deb55428514ce4b465759d52cc62725cb0800b002495a5a37acba065550f9c04b60a4cd0b26828,
0x7c9fd0d01778a0c0380e0016b0262e8bd5b4a9ae798266357d02d014f59d7c0c75de4a311d21f89a,
0x5f4100392a4611a1480e00249934ba040006e9c04cdc56f15303c004053d7c01c5dd3a311bc52533,
0x721cd634a378c344485e761d67545a080e973c590861504c004611a130524e9ed8e811001e60998d,
0x2ade30d05e2092d759d57602072dcf188210689d07e150b4e33a4e716815000818353a6f13354262,
0x7060d8e8ab54de52742607de37e05e0b0903b95a1754569ce95301300133441506e2627c9c87358d,
0x440031c3504c9a47cc427120660817b5bc079335421c32dc873595128130001347e30524156f13a,
0x975ab179ed1f23a06d3a7e5bc1d5335421001da08049a8c0620a8e238d2f1694c191962f8926695d,
0x4cdf97c65f95a284f1ff54a0e7740776408001014f59d7c1770462e8bd2a04d7d3e98d651d909a16,
0x1400950ca018e8010f83f97b585360200b6280d03c0e04569041c95f58d09a16101ed871fd06c81,
0x80360d8690c0c014188fa3f51c16020000040200d8361a430300a0163e8fcaa020169006b018b1,
0x6f1c403d434e9c1405535a41068dc985d7d634142042610256049ed7fe0e06ddd7c5d901c0700001,
0x2cc0b000010080360d8690c0c028050623e8fcaa0225432806518e8010bc3e0fe5ed614d9426280d,
0x950ca019463a0042f0f85117b01d6b025735bd5b40de60998d5f4c79256968deb094836795579d4d,
0x78d3d929f07495f638de38829185d6755c972c20004000040200d8361a430300a014188fa3f2a808,
0x225432806518e8010bc3e0fe5117b5853601d6b025735be2e8bd5b40de626a300998d5f4c702d01,
0x10080360d8690c0c028050623e8fcaa
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 642 63 0x8000000000006d00000000002dfe0000000000016c00000080000010082000080000000000090088000000900000000010000088100000000000008010000c8c4200aa04ae400000200200000008000000000000000000040600000000000000000000000000020002404004000040126050026040f20000000002800000000000000000004000000000000002000000000440000300002040404040000000002300210917061000000000000000000000000000000000000000000000000000000000000080000000000000000000001059000800a0118000000002222222cb3e04104000cc0cb200000800042180000000080060000000020028a00000000008000a0020945ad5609002022401180010000002a22a0aaa01051041413bbb33bbb80000000001109109998105104105333b33bbb8088800900000924140940125125d0eceeeecffe1111111104a2490410492c828124a288003776377777777000000000000000000000000000020100000000800000000000000000000000000000000000800000000000000040000000000040001040820c01021041b23b330031913302119983009000800200200000183002001800333bb83019889808889b220a01a320a0081320980802200000032000001bb898897ff76389d0581fd07
      ((0, Nat.shiftLeft 1 131) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x161b892ed808f100020a8f6368d0c2c3c007d1f04760a0011a8bdf08200000607c38038220a78c03,
0x19e1497c4025a45c4712ae47f1ed2ec4400059bfb624c163120028ba38cc0c112c44006399129214,
0x7c113c50831ee8e0bc3054b11002b96fe4c6d9b8af314001b76e64baf1bf20e4caf458c4c00c40d5,
0xc547bc5e29c51e0c44000b46ba0317001b76e6bcc5800a3a8d2103d56315000c278e2996313c45f4,
0x7c1bd6fe4b44ec06e1b91ed91c608335614b044ec44005653cc5430c6000c45598f5f47c1134f030,
0x9330375f02c08006d9b8942bc6d083916bd1f81893d1fb2dd70ae3f638cc63800c3f118d993631f4,
0x6b9b1bcafe88623984da36e08743117862995eb86f7026d9b863abc8f5f47c20a44f181ed8e0018f,
0xbca2188e6195e59369e10aa115ddf97c0db44f181ef0264de0c5f14c44006f5bfb0302002155befd,
0x78f110023dc47110011a75a1077977bf6086b9b198717001d076311bf5855ddbd786b8c44006b9b1,
0x6f5e1ae311001ae6c62188e6195e5b78577c3efec03112921486a5c0b5d610116272871ef02c5193,
0xa1e8f1ec9fc5925645b4941b8c6000241af8821f0bb18002298c4c28c40063b17741d8c46fd61577,
0x822fe6c700968a4c6000741d878577bf6fe6c62188f00c626196f0f2921486a5c355d6101168749c,
0x495ac24aa8c6c0081a187531a00140495ac248d38fea83308b0d554c6400c611a75a10869de5defd,
0x52d936fe4b945b86e5bb64719c6400309e330f1b52d9d81a1e77d4b001f21eeb96fe4c6e2506d140,
0x984da36df4555ad23d580f68dc671bc71dfc64000b82a9e27800199308c39d31c002069059dc6c00,
0x138cc076b64884029a1197c2ac740046a2f9e217779695defabbdcd822fbbc318bf6156c6f288623,
0x49432aa0922213ac78000c43254c32001938d98c6fe4b945f06e1b96ed16645251ecd5346148feb9,
0xc4000c74c278f139631ec40d585312ae47b20e454b87fc74007d1f0459f21eec8ae5bf931b8941b4,
0x7c313a343c0f558c40000bc3054b1300236309e3c4e58c40d58531292e51ae5b820e459307e6ed25,
0x7c313a343c0f558c6000c65e15a577beaef742fbbc318bf6156c6f2886236bcda36e61c3f1dc41f4,
0xb600020c7b9152e1ff12001bfc4a1493023162d8b60007361dc4daf987190003c0f43e5603e001f4,
0x7c116334358ff1d64dbf946b96ec2b90d250c838aa31d000c278f1ec740082e36c58c278e58ae6d8,
0x88cda36c3ec668db630f984906bd1d82e127ee1375ad800312b22d8c76616be1d849fb84dd6b6000,
0x5de12bf6086c6f288623984da36c2d0f9559d28d6b48fc6d5852ddf666d8001e174177bf5b1bca21,
0x3371000310b61697851a8bdfb77a1b85c2eb6000beaefbeef0b611a8bdcd7ee1386dff7582e85dde,
0x6aec7aa0770d154c740067087b1ea81dc345531d001715dda4935de84217689d60b0c08fd285bd23,
0xc80004955351c92aa031b1ec81fb1f0019e4b9a0916c76707648c324f893aa034c78002271d50076,
0x45b139849023322c85a0916c71db2300125c7d9cb1ec81fb22001abaa320916c71db21000380dd56,
0x2268d6787855033aa1ab21d3ec8c008bb234c11a555a0915cda359ec7b1d0da61c74007431ea35cd,
0xc8f2573724a371ec740045b1367a8dc94007368d6792e535a022434b1ea86ac32c900074130469cd,
0x485296ac8daa71e0019e4b9a0916c77499c5654d0fc750d26254c896aea8224006c6230fb1d6ba61,
0x7328da383e88c84c7ac80e83b55f1e001cd2268da383e88dd256484c7ac80e83b55c890019c1d553,
0x25000c760d8adcf6b8894599ec79d29168e6831373261989374703b23896b22a9c8432224005653c,
0x985ae8ae2e2319cb207e5587d1cd1746c8f23000499202408cc8b21230006c60d8adcc6b93798894,
0x78e33c8a140b6210e83b55f1d001db7698cc88000cc345531e0007a1f95447c33c871d0031325223,
0x6bb22c8c7a1f92d230000ed4388e612191b4c9f367639c8c001f479527220003a0ed570ec00c760d,
0x73f1d0008c7368e67920c799caa2c821f1d8b9ae985b10ec8c0008ca399e4819cb231eaa1abc762e,
0xb25540022e6b9cf1e26193d544891521d9d1dd134d1f47be488f20e78a30664bc2da17c88008362b,
0x67e0e485e3664bb2d6172d4006b9cf1e26193d541f99d1dd347be0e8b5e2664bdae5bf931b614c58,
0xc4c8c0019ec7aa86adac21f222d4b5001ae0d9552ec0044df4921548c5551dc3673932526617bc86,
0x3c1b961320031346a8e74cb5002fdbc8da36c89791d3915a0c808c74126c75b188cbb984b5a39cd,
0x85120365a69257468954001324c1e45b1d676e1a5240068243c41a892a4e691a65d1283485d92e83,
0x33de00a23f666332d02db8e7509ab70019c69a49946b7060b3ada480011644de474e455dd6c681db,
0xb6e39d426c8800791d3915775b28e76e14732870ba174dd1c549f71cd562068992126505d896657,
0x5b1997625995c2a85f22c88007483f567230028e7311c548cf1cd5653d41204b7a24288fe82a2df7,
0x1ce335594f5048122872c89e12ea57ae2c297689761d76f4b70ba1486d96648251369ead81813400,
0x688569432400313c968e74959541d1210814a9516adb0aa2412372200262c8e8e731374f11c549e3,
0x4715278c738cd56207245dd6c69da6762beaae5908322001e12ea57ae2897602e5be8b7f6466f971,
0xc8a45b1dd2c8d9c565504f2621d488c9553211ab4a521aa08dadc00c83229884dc8d9ca39cc4dd3c,
0x665fa772179f82ac90006b5df879990b82a850c29b2582921e000d13323fc88006c60d8adaeadd30,
0x6fe4c6e2bcc9a6c343255d1a86924a87800292f4869d4c98000a8d0845747e5b791b250002d30a1b,
0x6fab5b01b770174476687fcc28da1e0019e671531d59b4ec72a343d0f15848a28c8a1e8df24962b9,
0x7fdf76d02e0aa145d125291a39b29c347224883d24a86a8005692bca6db7c9000742c81d92587a1d,
0xd01691db005dca000926516fe4c955b49540045d193072700258ae5bf12a4c476d56e2507e611,
0xcb80078c6b4f16e776107572d001bf6ee51cb0009564c6ef2b001b86d250ca8004ef273048f46f29,
0x67c956752ccc4006fdbd92eb86e1661e3131028ecc0008d72fcbc006c6237cc969f32f000cd34a3f,
0x5accc29922cc4006c5ae88e6197c96cbf31cbc00cab2bcc80093d22c8b306496869713102455168e,
0xe19d0d078b211eaa031cd40056d685fdbf92c6c6e11d5986f8472229922cd000bbefa6533300222,
0x32a3f4742b90c6c3499f5a55c53c5d92dd8c55b896d9d94c454799768715000961024548a8e67c7e,
0x16a3f4742b346431749c92c7eb02826e01d11478abd9706855a300fb2452c9e2a7bf350033597cd0,
0xcd313c57357846c474d097c961024548a8e1fb22cc078931b86dabcc54005a55c762579665b340ca,
0x2fa74334c0a4c6e1b6af336000831fa45cd0007846cae11d6f4d09325f6e1b610245af07ecc000,
0x33d9a630005816776d1a459d895e5996de10aa115a7374744a1164bce0007e44c11e3668da7a9f37,
0xce2fbcd91a2d5e474ddb915995b18c0e08c292368565b7d1130d6a86b15351c862589e8453997c6d,
0x846590ab3a002fbcd918469e474d9aad9931619a0002305a14ce4007004a8496c2319a000c20b614,
0xb46c85315474d01bf2f6680063229962b96fe4cce59a5833a791e14698c001691291d462d5761f9,
0x5a55cc5518468d676e14668007625996cd04751312ab93082d8519976f15c54007911a459e18a4c2,
0xcd8b54611a790d674e14915db0e16c23212c571eaa0326b2c84f87863000cb83549aa86b3150019a,
0xcec00335fdb5644309af61f2f001e476d5cc5400bef36bf51a791db5b19a001b16ba239858c66afb,
0xcecc230e11ae5bf931b6162c9cf1c08769b6933b0011db55f9cf0005d96b61dbd139afb2a1da6da8,
0x13a4bb281d126c4cf4cd1bd1d6680058167159b74761da6da8302d2a31f7cf4005a55c76259cbd67,
0xa38290c02fa25380f33000222354d1c8a148fd2233d9ac551a45b3b78629308295d96bcc6116fdbd,
0x1986245c6a001e8804e140e56cec007911acd9e18a4c20b614ce06ccc11d1bcd097c96101221e28b,
0x1164b1140034328475133344a8fc9cae4d1a08c20b61486c7829122acc3d096936f2edced8a6346a,
0x1695706a469db8502d8a6b99633a1a8007625995e5b0aa1185c6a59c45cf0c20b614ce06a0004a,
0x22400ae658128a45df00bf98c0019a6c5ae63223987301ab3636d18469775b1db8502dae6581286a,
0xad8586300075a1385a1a76d8c3082dc5d4999e367edf99aa789f4966300023208c5c005df17224db,
0x88afd35722851875b2ff4886e8470029b3a001b16ba239858c5b1f0233178d9d330ab9961bfce64c,
0x2fbcdb3a6c5ae632614a0895b1f02322c2240075a13869db4c089c5d326f2688bc2d7ee2022400,
0x640cb002b99604a63000888d1c8a3f48b3130cc2ae7141f13270244a4df94c8004a2d56f1f9a4d32,
0x8be440a5a66a24a6e6ed4f81b90ece097221e2c60e040a9a5f0aa890f43c514866a91b86111684cb,
0x3082d32e4b7005d881676a1a4928cb001b80764c94dbdc08cb59db9881a86924a32c0031dfbcba3f,
0x6a1a49294500236881f96f12b514004c1326c5ae88e6132d286f1a6912087edf999e7887ccb0018c,
0xa4d2b6f1450025995c2a516d57e52b9d1a6514003082d515fb342364ada65140059d456992bcdd2e,
0x9316b8db026b9a6966ed3402551d2333c9c32a82acc7822400515ae8896bc88c248b14b54c31f1f9,
0x4c22f591a4cba4d6892332c0022569571d68421385a1a76ccb76263291451284592eb959db8309fb,
0x22f7ed6f856fd7c1b26ba61854008218e8bdfb82000231a090f1082000581fb1b06f8a6b97845d,
0x7ee2f689a493608002fb82208001bc69a2082dfbc400032efbcd93082215231a090d6f2f85dae674,
0x791de842177582e86e7482336581fb1bd2bc4164b49bf931b8941a26d60b1a8004c128c420858164,
0x29945cbc4559d450015c581de85c6f3352b32c005a5de842177586e32d605d9fb6fed2224001a889,
0x8421775a748208900315227104f8cb75a10859de4c88900336c5489c413e32dd67621085a63965de,
0x591a468a4d51400c41a893932002efbc3341aaf28899a354d1c8a1486e3f488cf51489bef3a791de,
0x6d5aca78c50014568a46a79ac58400c2f0c57400575615e8ea3a8004c22f31e3f514cb48ccb00132,
0x91932245a848da723aa35e8003152b586216ca4682cc769091a80c5000cb1b22978561000c55860b,
0xaaeb8b165708a3f060cab3a5f02acd9d22b821c85e8006c5bf6e1709d0008362bc75d75e608001b2,
0x946746c6556fefd5c2fcca9cfb7d7a0022b8edc89d0005e92b517109264e9452e4c24669de16f9af,
0x75dcf5e70b0020b6bdbe9d257ae2558c5c875dcf5e6740022e8c6310017a8be0b785be6cab84af10,
0x1bc2e86dfb3ab0d574c55917a884cb585e14af109d145919af6fa57ae30b8ae08720c5002558c5c8,
0x5fde095dae6beffc0301c0f04c1945511a668a49584006d1bb925450030360ccb0015c581e477a17,
0x680da32080024993a516a0164b9a7aac228fcca965ae6bd8760de06dac5b10185e8006deb5c76fc,
0x1be585675e9a64ad443404c6ee596b9705d9b49365078ddd7822903c1b472c66a12e541a72b6a7,
0xbf1dd6daff472c9b130003c1b05c46b19a84b9a7272a7a301a9d000822447edf959d2b68a4969a08,
0x8204a1164b59c117eece911beb157f782579d1af8200073dd2ad6ea6dac50022995eb86bb1d61d83,
0x22087c2ec3000761ed98e089d1fb7e5671152bc2e2087c2e820006f1b59270b002368f5e39d000,
0xa302806a59a9c0e3d8008a63378233002ddb39b65eeea74b310022f7edf959f0cc2d2b701b992f2f,
0x31e3f911c092e330741bb76cecc5b67ade971963472725c1cf748a06bad4b5de005ed93d92369c9c,
0x7e5674ac459c8004c1a892a4e691a659d287edca912080020d8ae084c32f6a24a939a4699674a1fb,
0x98c454ac4c11eddcf4006a1a492b37001a768ea7b7400699a29264900208761ed7226395644699fb,
0xa99bf0c6c04fc36cfc006b98760db66e32a92e5005acab11a806142b92e32f73e00249cdd2e4c1d8,
0x464b942cd05818cd2cab06ed084366acc453aa60df3f0033293eedcd0c6c8825b36db489b824a4c,
0xcfc0031b228fd3e337400012b342596bf3e8b8a49b27118d875feef6c62188ef0bc8dacfdd2916ce,
0x292b9cca4f30aed5ac256c6f2884da1aa71d026c3412369c9c3372e8feb3a0ade0ac3403e9ca301a,
0x291e3aae715fd6b08a3f731d26accaa3ac1a8a590157a0033f12a4b945b80457bbbecebaaf020dd2,
0x8b8a49c5eb9573293e4c699b84aecd343349b16818d7a0033f69a4e946556a0166fd7a4ba2eb7da7,
0xcc6d40441d78263961d76c56ba88008b940cadbb74970b39b10441d96272001d86fa635ea72719ca,
0xafcb62891551c7a2e07c2fe892fc003081dbab3f002ed062ceba8831396b6c6f2884da1aadf001cf,
0x7ee445e930821a831e4e699287024b6e17bbbef09caa2cca4f932536f6cab7f3f8a6b91fb3490e83,
0x8ba34290c29c55b7af3293e4ccd1b8b3608002748da3dcca4f30a347024bae5b8cd17b5e800cf567,
0x9cb0b7112b7e6348da3d308bf002447edf9c3272001be6ddc4721c6b59c4001677ee445e9c8719ca,
0x2fdbfe080023d8da34309b9001c06e64b3d800315d68421385a1a77b155a4f62ff2f7626382045,
0xa8a086c621963399c800c0301a880058e53598181c614b104ec02086c621c892230c5e846dd11e72,
0x4c11eddbfc00bf2086ba57964d019d81b7c0078cc2cca4fb92d5cd2fc9c9b81624bb11bfc1b04,
0xa36869809bc02df1d243a0cbdb9340932536fe4b0600fb2741001b814e4b92815d000095e590ab2f,
0x915331cd4e493341cadbd04009ca2e4f1506bb4173dd5b7f009c800cca221b8c68fe2648807c88c9,
0x6bc059c97f61eefbc1b16baf288e2e3683601e8dd073293d3fcd2db1c9194cc75914749c800749cc,
0x1ec4b268d1381b90d3c1d3420015c5a644761bec2db7ad4f6475b9cdda369e9cbfe118582e86f2f,
0x2f440009e4887826a81a0865d0c00762ff846570b86f15e146bc056b989b756b5d9bf17a4b8981d,
0x95f435adb1bca2188e613682d8508997c124f2c40c3441e0335313d2b895ac5e27658ad0800a3a8d,
0x821aed08005806f3a8658470da315d6be572789a48b45002efbc342580d017c6f3aa11b770d575af,
0x822c6c044916e3fd174200255cca4fd0afc5a15b6fe4b6e01dc0d66b241bb184916e3fd15d8a8a57,
0x75d2293f22d14009273769e46a71be6deb8d09cfbf16856dbfcb24b75d426e01d95f0359ac96b81b,
0xa0f47002fc5f55b6ff2c92db8c0d66d15d8a8a57821aed18005806f3aa11c355dbf5b16ba2195c9e,
0x1a4352a0d24001e834b4a9ca7c1fd20005ad766fdbdcb24bb4ab86e1cf5ce4f1fa4306e4a1245b,
0x1fa43b241bbb0006e34b92dbf07eeca9c17bb0008ff4a3474a000122b6c9d2c008feb30ac25b2f4a,
0x92ed21fb3490d3c0ac1b222a0b48009573293c894f03022344d2122d26466df4abb24c6fe4bb481d,
0xa7cd4919b7af4400ff234f0fe7314cd1034d20001941fa72a72b2bd1003f02f23a24fed214cd2000,
0xae014d224bb481dd2893d26d200246541b7102bdd2800d201207650a9c1807e3fb2c2bd2000d223f,
0x583420011dd0b46bbef0d1db16baf288623986573682d8521b763383406f3aa1185e5fc355dbb1cf,
0x7ce3a4040002720a25c24047ac6d4a7a99d9f34a00093152a0d180015a4b6fd766c5ae886571b1d8,
0xaf41d942bc6d418b2c2bd19426af4aaa1011ea89d103c0c02f4e05100112733440cd485287d67d01,
0x8e9cfaf2bd076d200332cc23a001a3b490100051cca4f1440073eb805348144a968e1d8f49610245,
0x88e6195cda0b614763383406f3aa1197f0d1015db485173f3293c51002b8af5be0764b1445100334,
0x56dbf6f44e92ec407451002efbc051144005ad766fdbd92db807573b10608504ecc0006c5aebca21,
0x739ef8c0ae001795989e6e25048818268b9b268c10d0100342475018763d6df306c6210b61414568,
0xd26466dd01bbef01d07ebcb4436aec6f1be17da7b76dbae29c048780cec44f54c66cae254b7ac511,
0x1af2d888b7001b16ba2188e6195c6b0b61486dd85806c474d01be1185e5f77655cca4f2f48890ecb,
0x2e688d20008896e7761075746001bdcb2b893dcfcb4001b8cf85e6418eec000d01be1799063ac400,
0x73f48ae1b66f570d200095732d2947d2c0069964688569434a001cf775ccae1bd5c1b8caabc4887a,
0x93d222f6432e47e1d34c5c1b86dabc1e28818e64a28c9d30006f702b187816e3fa20c918e64d3000,
0x94d7b32c50a894760b45ac4005c17d6e24bc1b4dac51dd2dc0876b10016059f00c0704d3400d2332,
0x309c28bf469e18a4c22dd3cd1aecd32fcbf608ac5dd841d55e700ac400cca4f2f6cbac5bf92db8,
0x8f6787ef4e001e073eb86f5706e1b6af34ed1b481af480013c455de734b91ea88d3800d1b48bb348,
0x455de7361085cb9a21d60b86e86c785bf021bd8551f10d2000bb34cd3000784674c11a991a077a17,
0x1f87a90c9bd0285a14004c11a7ee2f681a890e4a14f4e000c2d2255cca4f888bd90c6b1fb4ed313c,
0xd3b147428500285d39d376e458521a1f82e1c4d975b144553a1e0b820689a1400cd9d076115c5260,
0x5d285ceb2217522454bc85c632da1390dd61f918c51d0a14009928531863842172642e8528376c7e,
0x85f4e4573466b4e000632da431f874cf2b97005da534e002fbbf6085dd6cc030132db892dbfc1b04,
0x8502e1c611455f92e07844e817df4f002d5cf2110b86e8512276cb81e116a05f7cf000c89222f211,
0x24000d3f341fa43915154f068028b81eb15a0e66a049f26a601a000ae714cf1c012a44981d846b15,
0x18e1748a260ba142e1db469167625998090ae71412b3c1a0001f87a90e83a0740271f74767224183,
0xba142e1dba211a1e1bec0ab55c1b6240008a5e0cca4f88867a170957169c28bfd3a2199068bb0c6,
0xba1126878a24818993a01cd97e65959e44760f6460b8003025c1b86dabc26800bb0631d21748a91,
0x44e850006b0b61476d1a762576b8b7889ed2dc007833293e222f64319c6b1fa642413c45715850b8,
0x90f40002b8b51beb50008896ed19cf7a51526ab84f0b91eb15852810ba11a1644b51becf0007ddf9,
0x700f66ca4b60db8d40001ea81d032d5c32a93dcfd39f7a16114582e85315d3c00912d4d38002f47e,
0x885b1cf34c454b9d3c9a73c78a07500ba1476d1a4593c3b8b900211a26851f2448980795dd8461ca,
0x93f40d313c8f4aeb35b8cfcae001a32b8ae000ee3c522d3000ac5ed3ba224546bd333c0015c5a4b7,
0xcf000791e1468b9000b97911a45b3c6c62188cb7580ea1b30d4755d1bdf485cae7b5dd4f0ae00332,
0x7226491090454ee45913c56147e6110b8900011a463158502e0b611885b12e1ca3d244499f969a19,
0xa6a97297350019d1de0054d97218aa45e00002003be2a80000720eed3122a4c812e000888b81ac67,
0xbd8005313dbdb354373b42d8d43400695a1be597be33bbdaf600335ced8d8090d8a90d0033565db3,
0x59db87f72893253a087848aaf2041aa4e8c6f09f4343367477aa2f654d97218aa45d0d002033be2a,
0xbcc38886619672f96e113686b0b61476d162e10d9c9673411d12a4b6e33f24000a15f94744512a4b,
0x452718c59c7e90cca2da824547a2b800308ae78255cca4f2f74090cb957169cf1d8241b16baf2,
0x6fac101c05a1b240022e4f1ae1a16b61dd56be22874c6cde9bcd40045913793158515c0ba117e6af,
0x8acacd400a068219064001be6dec4cf0006c5ae88623961f4293399a26c69f3768cd1c929ca6dd2,
0xd0000cd734ae5bfc91765c1e330c586e32a88922c8a6005b3c875a7cdda3a6e9c19005af0acb74b2,
0xd3ded8bb5000335d034f8b93c6b9e07556bcd40078dda7496ba59ae6f9b74972acb2d6d3c00cca4f,
0xae5bfd462e74b24932225d9b8318d134d129806405805af0acb74b208acac90007b74cccb5100340,
0xd40008fe9b7f7350011d7fdf98461659c2e0ab2f8521b76f357121da59a7cdda3a6e9c0b243d407e,
0xcd2b9631bf7004a6c576888718521b76e1dd423fcd5fdcdd67d4800318d134e604882a844f07e53a,
0x54d273b7550014c4f475d500031a226c5ae6332f85c7e90c26d4c001a1b16ba589672f85cae2b800,
0x1ea4522122acc3da4dbcd56c7d594c4f5d1322b4320000cc791dea849d1721b56003540cc79aa031,
0xa4c3d320004f0aed4e1b0bab46b8c8320005da226fcd3ae5221eab4001b1bca2188d8c984da3447e,
0x889f2ad0ae61cc8000f0488d3cd6950b8b8ad0007f5ff8fe82321ca3c122454d3d4e1b8882e6c623,
0x2856b2d8002bab45af5600221960d611567d4c00264a14eab4000c859cf61161d961a7cdda36c69c,
0x7b5e98bb3478d8c5adb12e00095732d4a2e323158521aa3c2e846177e7536c7563c0b890d22454b6,
0x7ccae001a66f21fd58005ad76269bf6f64b1f9b8afd7316c49a0f520033478eb9631bf6c57632000,
0xbca239618c9872f844da1144a9447e915f959ec77f6821e91522356d55abaa033531d12087594921,
0x6f64b7c87aad5b8a06825cc191669c2e0009618c1147a59e827f4b6000b62e0c88b8ae73f526c5ae,
0x5287d67df38d60c8a9dfd54005ad76769bfcb287ae51f1e8c80022e4b5ed73de02d9b15d987269bf,
0x73dae986f65207d67f57d6235831dfd64007cdef44758001178a9efd5c000cd9dc86f63b6f600148,
0x1f59fd6f5a7cf5844624979dc7b199d700045e2ad5df397a24c99dc9e599cef5b00235831dfd6800,
0x1291f59dfd7ff2ea0b5b729ed7a5ee43a999b1cc0a912a4c3d2b800d675c67479bdb5b1df5b00148,
0xd59d71e97350947a08cc280cf980b6001d8c90aed00b8749e3914c86c6f2bce2188e58630b636845,
0x7e4b62e255d0222d587149a2e3d0682d80078de08b8b80016b5d8e26ff2c92e51ad2b993d2547db8,
0x9834d175e0003158521aa3c2ed4e116c5f9822b4c00c8002efbc0ae46918c561486a8f0bb53845b1,
0x962594106757e4f000c8469d8781b19604512a4b5edb878000bf60888b00c046732db892dbf12b06,
0xc11b892f066fde0001e03d0f0489152f2117e756499d893e0888b00bb0e243963c1b4d780006c5ae,
0xbf60888b00c04718521b32ca4d423f6e24b7f5bfd370693c008b9e04611d761ffd46df59f00c0703,
0x411b182222c0071850a632000886581150459d5f43904000c8469d893db19604512a4b5edb832000,
0x6c4a482300320003b9c487737cd64f821b188658344a49b32400300c04dfc0e4f000c83c12230e11,
0xbf0c85fd6856ce2320002e255ccb40780c84611d761ff7e61159c2e0a8c38512276f246072288660,
0x2a0004fd9b6ce37c69f3d6c00c891048b50001675d0dcc90007fdfb475e00016856ce256c008a4b6,
0x290d08ba596b9920011a8b1492c000741d8cdabcb225b98f5b23c526b592c699b4852922ca82c29c,
0x78192c26cdc2b342fe2e4611d45b5164800370b07619247516d462e8c734290a86480075b1098d2b,
0xb35b80764cb39d2d70007a4e2957325da4c6c6f2bce2188db837e4b940dabd2f50b61486ef776f24,
0xd7c00781f9847240a9c49b21d34737cd75e0035c781f9845670a9c49b21d34737cd75d00244711c6,
0x4acd0d42599b1aed80004611d459d8d462e8c7347875d79b32d7b5fc90d0d426cd74007120b91b37,
0xd75d6859eb781f9c912bcf70b88192001eb4a1308b1327ac007635fc93607b5eb9c5eb00255ccb10,
0xa999d0dd4e1dc8f6b6c1c6c1677e6362b1a64800781f984724cbf4f7ac006496b6c6210b61486ddb,
0x7b5168ba31495d2915e1cb1ab7af5c91f5fb39bec901d92ee0340218fe599b10a44112d55cc3128e,
0x5ae446c6217906c82e46c93377ac0064b407a5e6c256bc29b1bca2188cbf3682d8521b4611d76dd8,
0x3ef600016b5d8e2d74007af403d246791db3e214912098b82d884fb74e486c49a499d07ac007a5e6,
0x32f6ba319b02ad88003ed9e632190b61b7ef61001e938a4c6e0df92f24174e2001db8502dd4d8c,
0x10e7fccd8fe82d8709c28bfd8b6390c2b8a4c8787610007e0e18c1b2930f43c4894a6ac33aa363,
0x7ddd8d87241165896c2d6ba9b8822e8c4d178762845f9d8d9ea06820a76100296a4dd20f73248b63,
0xd01e6c270a2fd16468f07ddd87b52d8c5d2784b6a642d732964490e7fc3dd8a932d8003d12e4c0f0,
0x7ac00962d58d08369eceaac11941a6062e47ac0072b60388b67ae29630fbc2644c28b92fd0e00361,
0x8c7402e734b575c7ac00791db85244365c4c936400116d7f51c922e8c4d017cb99b0d5851eb648c2,
0x4c1c4d32204ae49d3000c270a2fd18475d87aeaf7df518ba312e4ae648c27ac00d91167af517a62e,
0x1d8786686992b7e6118582ecbe1486dd66b9548bb5e2935c001920b61b308bd90de08b8fac912e,
0x845d69a11d552ff36724d7000d31db8521a0ba11759f94774c0034c8a658d711a759498426877b4c,
0x918b000229961e19a1a64acd0d42596ba2e9b0a427e14a3c2e8449b4192241800791db8521a0b82d,
0x19000c8b504892b1bb563e8006c6217ade637255ccb40d335c2c35f7632441992308bd90e2e3e9c8,
0xc024f5d0e93e864699bc825ff78213475d6190004ad2834110761d048a6026c6427c7aa3c9a2922e,
0x8b86400229784b8912d5d01c8cd22e3e800abf517de2e8c4c2784ae2b800bede6bf60895732d0222,
0xd02223a4d07fd10d4244981227209f26e2ea3ca42b800bbef02c35d19309c28bf4611d2b8fa30890,
0x7dcc88b8c22b8008a6312dcb7001c4721c670d678b963309e3caa55d01062c0008230093de959f32,
0x2214106b57d666e0df92d67174b000064beb09bf15bc28bf4611d760ae6c6212c0b778644abf51,
0xd80da3891a438b62de44784b6002fc56cb06c608c024f7a567ccb40888e9912af3c1fd8fd2234cb0,
0x2e644abdf7320b0000c22422e240008a4c82e4c8000b72e0b988a441aeaf7dcc837c006c6f288623,
0x209919a63e1268b9d0268e2001b1bca2188f60368e2d86462d800c270a2fcb0bbef02db5d24229,
0x388007986495740728fb3d0b6d76fd8222293d743a4e27fcf0759fb84cb60021944d9e7f5f7a08f0,
0x75a1084e16869de7edf976f0c2333d5d0f8002fd82300c04cb6e24b6fdc0c1b045d1ff3c1d67ee13,
0x7e5f4845740ba14115db9621d4599e7de81a08293c000865133c08c679f75d281a08450a6583c000,
0x9642e8449e41000761d06bf1f964cf4100075a13869fb5d2fe7c3009865a291ae8b8fa000f83c1ff,
0x48df73372ea09261edd06fac0388005d191bf9f436f00c0523c15f2c1b2c51d045011a6b8cf76e14,
0xc2df94acfa00118475d06f9ff7d2b55d1b73c000389b1bca2188cda3c1c03da4b945b86f0fa411ff,
0xcbe146b9db8b916875f7cdd9ea6e81a0a860a43d960a4d88d133340449d27328e3e8003c1d63ea16,
0xbf608c030132db892dbfc1b045d1e07fe13475d6388006c62188cfa3e118475d87fdf97d2115d02e,
0x8b8a474885c026cccb4048a08c8a216c485001a6672be41000681a831e4ea0da62892b3e800388fa,
0x761d06fa63b0011ba883c4a8e418006e48ccf5743e92e91930679be761d0a3a8d98d044acd09673e,
0x60ccd885b141800439c03da4b945b86f10649a2f680a290e830991000209919a028a43a0c2643800,
0x2832e886636c60861d83c0053cab40495d721400700f692e516e1bc4192349a2f68243230268fd74,
0x681a8982bf16906001d67361084e16869de76c8544106826462333d681a890e4a93974099a6a0d23,
0x35a144180060db8caa4b6fc4a17576419d3920b3916b668058499428b9d01f89a4180046a46761d0,
0x441b1886580b56300208c030132f046e24bc19bf4400035861982c1168d600174419b18872e919db,
0x5d1c400192791db74e14916090ba1168249bfd2070c0087646cdd920021944c8c41b371164676e14,
0x1da1e795a9839f381a286b43d4fe8d1d472465630016370dc445a1d2310641800791db852093648c
]

private def ch_2_1 : List Nat := [
0x350d0a0e5928a118586f0729d58e0861d83c0053d01e37553c070006c6f2bcdae884da8ba3120dd2,
0xca9b6d02228b871cea14980a42880041918475d8741c371116876466788c681a890e4592974b1c5f,
0x3b4a8001c31c9334c48b70c004fd3d22dc3002f4bd5da2a2f72a000681a8afd060020861d83c00b8,
0x4fd534f4ed70c006e32a92e50495bfcd2c858e45a3ac10e07405a58308a89b32270ea80c53f54d3d,
0x22d331cc72491c40008f6b48b4c64172c8b00125cd2c8b0163915bfa38381d24c76a6cc89c3aa031,
0x2a1c3cadab749da9168e9b1cc3568b331c472c8baa3210dced520a8001335387372c00cd038b22a8,
0x356589b08b20f34a380d03400b22c058f39b048b00340749d5916c1a1dcb08e4b26c8b0369c03400,
0xa091d271c092ec06e1836c6219602bcfe43bb87e03400964a26c6f2bcdae8862336a2e2a2148682d,
0x1f88b00116469d8741beae2b52e5b7036748f5b9d01c0cd2c0034002319e69d045d106034ca3423f,
0x5519ea1c9c474d9bfd74034008d88b22c00bf51060d746e24b365c0474a2002212dc2d2e234d018c,
0x1b21b97de0d12460c1a09153c1001c000b6388850700d791db74e149142e844a26c6210b65822c8c,
0x7028db007b22c00231545b16f679e42e62946a31742b86f85a6f41cd2176214006c5ae886239842d,
0x1acb6001d06f9afb02611ef13a34a80011646a1d741beae0b95b2fd6bdb1bca23984da36c3ec3f19,
0x2d91847634741be6bc970b4c21aeb597e2e6dcd06d9912d800700f692e516e1bc2a1261ff2eae591,
0x945b86f1974987fcb839ae591aa02d6ac3254d4051ec86a9ae33dcf9865f94c86229a1870b600236,
0x6f1201feb90b4c21ae2e645ae9865fc4cd0a36322e3329313ec0878388002d9f43c1f2700f62a24b,
0x88cda36c3e2d9137d0978d8e246234741be6bc2d3086bad65f8b9b7341b664485001c03da4b945b8,
0x8c42d1b21b575be6bde0ae2618f5cf8eb4022c00bec0d214850008522de474e458496cbf5b1bca21,
0x14a373880033dcfccb402247e0e10d22400790b946a31761ae95cb60015c580ea790b98a70d46a1d,
0x509abaa037c814e7087773a403880034c38aa1ab80358389c2cee976346618b273880065d9954da1,
0xa0a9f0ae432402d0761486c1aa327d03e4db24e2ca07e1e942541abbdaa852037388002262e290e2,
0x1f59f9bf57d635a348006be6195e59cbe5b84617c3c9c700f692e5159d7a6e1bccb8d032a3f7c8c8,
0x18b274f800ae2b56dd675e9ff7f5f73223f47682240d20ae4370251b01bc1f87a50950bdb5552096,
0x959a500142cb2d664597665561545267f5764400ced8a4f9631ddce71e42644009e54e67d6300066,
0x644d370f3b65d99694554f87773b5890a56949ba710006298d4f9c30019766455c9d27d5ddc7bda5,
0x2a846179f4a625a6f695c758dc334deb002017a0e18dee167dc983dc7002619672f96e179f4a4,
0x844899f4890022e8c5c40d8057ae0071d97c8199156a8ca5276ac8651e6f259c4002f458e6c34600,
0x48a6cc897a001c03da4b945675e9b86f32e3363f7fdf7322820ae432402d8521b711ae98659cbe5b,
0x1dae0da868ba3101496102450a97a92dbfb5b2a4953f0e2a82288646489001b8076d6cf32c13925,
0x8502dd4d1d9a2347d0890011646a1d6f9d8388d22251d9a1b99b8900b6147fdf97de1159f389a9b7,
0x667267a16338800ce4218fec107c070daab539bc0df41aa28d014d2002af7dcc822c0022cb622715,
0x34a516f2e4480e223dad5ea069059f3b556388007b1df6657a0014e1f59f49d17d5e2a979f32d224,
0xa3ee803ce2001db046ce710004611db55d86fb3420e45d012578f2acb1abb5ae06dda859c5f34259,
0x45c4ba88304400853534589ccba8fba00f71c008b8e2700f66324b59f3420db871214d4d162732e,
0x92e5159db86f011851c7d4c7ecd2454591a4f0cd2732e76088a0ada9707a0fc04532a80cc11001db,
0x9dd197e87600229960b95708b910e26ba6104518475d89672f844d059effc2f3748011001c03d98c,
0x6b6069059f3b5561d800539631f59f45e2a7d4e2002cdb6db8076ce74876931bfb00364fd9b1d637,
0xd29c348004745f342ab965bc6ba2e8c476cd08391740496ce76b2c6ac1d92ee0349a898ce25e88f,
0x6ab1b7ce3783d9f5580065d9913c4f0009c03e82a300506a9c3880096f2f85c9c03c25a0a8cacc1a,
0x6ce37819f313c000a8d08461751ca670de838556a3682a24744081a4cead1cdf56ce0f29800016a8,
0x90ecebaadebbae320dd20e0d1b0332932531aa31348070d93f38a6313ca68026c7a0e1bd6f9be1a1,
0x85ca170de875199c9c6a002009b1e8750995486a002449c9be59c76700cdcba4b9463f6e01d6f02b,
0x5586a0006aca2c88026c76b3294d3fd6d9b641978de021a800016a8a71ab069474fe8c5586a0aa11,
0x67d638ddf38053965d997d610155dc8906a003340e0d11aa1098ca49b1c3ca33b65d99ca45577127,
0x29800d01d2a65cc72c76001677fdfd1763f92e51a082b90db86986a5e88f6b71b1a8001ab40539da,
0x348e200282a04290a4000d005b20a68026c76b329313f1399bada371d5f5464d20002aca211d8df9,
0x748d2001671a9e01a800cdda3a70053891dbfe16349be6deb534800cd4d1348d2000f61173598cd1,
0xa800475e0bfe118582a349b8caabc4fdb766f35a5a37800757d5190a8003481d92ebc6fdb793296,
0x68e9c0d0050cc2ad034f1d9e03d82a00334b202a3d845cd4a698cd18026c76b324fd9b8ddf37d511,
0xa71be6dc05ad4760002a9865bce259cbe17291e07f45d8fe4b944456e1a5ced6370cd11a8001ab37,
0xca1c31df3bd619965d3e1564294a566e855001ae8ba310a97a23dadc6c2a0023f7f567ce33768e9b,
0x22e1a8a45e855d0125748a664728bd87ad614867c7dd686a00293a643d0f1cc0bd3829800cd0d1,
0x311cfa97280d3590a8005e855154004f1502207e3472873f32434a6000a415740509cfca07ad6455,
0x9865796f389672f846177fde07f45dcba4b9445ad58456e06a298a4155a5cedc333cd151d3ad01ab,
0xba86a001504b4936a034a8c550004091ece6f81dae2cd73f34d004f000b67604f7dc291d82b90c2a,
0x475e0575ae144d09865f13d3c0c3441546ab347e1ea439142b8fc3f5654c424ed67677044006e01d,
0x6fe4b1aa722e4510a8006c6f2bce2188cda224112402d8521bc5516469a70a95c580ea2e46cc3631,
0x51cd01309759e9d11c4f0011646a3d0aa292e6721a1766ff2c92e516e1a6baaedb9c180a80024176,
0x1558713d186ca21d4c2d0a8007604f13c0024068154005da3661dbfcb24b945af6e1a69665c5cccf,
0x23fa0868d48d31e1221a000d012d73c7ab00680021aa3dd52674013c000a9e4c5614572440ba11,
0xa70ab1a000469d81ab52ad5506df3787476001cf1a87816681a701a1a80048aac33da39661d6bc6a,
0xb268c06c760015c155f7321765ad876ff2c6f64b7c9b85cc687f5671db158504f0ba11455f91651d,
0xa800d091d7fd607ddd87e61185a570ba1b264c6a0c7622686204078989700078016ac224002a41a,
0xd2c680022e0aaaf1a1e42e6b18a51a4f1765adbf6f72d92eb86e01d73d7325d677f63f16e4ab181b,
0x1ff7f63f47468571f7a0897d011f73c7ab00680035234c7848897000b91b221cb6b86c8d373e1d,
0x25cb9264a66bdb295d1dd0e111bc680021d919a82980092ac606c990015c911d86bdb29651d34097,
0x572440b8d8845f951f562ac0059d831a1e4c56140b8d83675651c68001161a2ceb1483d009a66a21,
0x5cc1d1a1b72ad16875922a5a769b37a71427c9872e7422651d16dffcd5600ba117e468001e4c5614,
0x2292e4555d96b6fdbd92eb96e33420d73d01cf76a14b046015400243305d96b6d9bfcb1bd92e51,
0x182118854051df925f3c59c6800055243301a1766d918469bfcb2515cde4c54ab85187356216c855,
0x7f63f474d33462151db269a1d25c00912726f1af59e59340ca8fd4734c83003152ae146f02e354d8,
0x5ad876ff2c92e51495b8075731a116469d820df225d672a61dcf04e182141380069da3a70a9001ff,
0x2c1ca0a80021709c28110a8558c4b95704e22e4418334d01252e32c5d811002d5ae5c01800024176,
0x5806c7f6218fdb134e2213800bec0d740fb269b1372215bc6c138000aafb0356cbf4dc0a80057064,
0xbf56f3a4e65d864003093170a154000442a790b98a51646a31d44ee721ed47732d00f448a46138b0,
0x20b91932231a090d6f0b0c08fd2b48ccd20c0079a55d0310190dc5bdfb1bd2b728f49186800222,
0x6e24b70097001b1884837ed6f231f088261215ae9e23120c0020c858bc8c52483001e1741beae085,
0x85dd60ba1b156fb7346820efd5bdfb1bc9782e464c8c78fd2367865a2068000854c22fcdd3260d2b,
0x20c00741beae0b8ccb401f838b22a80c89700035c78350022f8f5b9741bec49c0b0083001e477a10,
0x34008d88374e4525e388ca2c6b8b83d9c092e5198732d01b86f1530e25365ea8685b321a3e861f3,
0x1380d7356c232fd849b1bca23368db0fa8d0d4837c1f4985ae6be2e8c55523dad5631b77d99c714b,
0x88c3aaa6c86ac3226800735f0986620eec825c836ac3225c0074f2325c009168e0d6a80e72020c00,
0xc89a00137269cc0d68e268006c9c088c3e7d0a844ca800116469f2269b2700a888c3e2ac0055cf0,
0x891f8bd27a2a000230db26a362e232ae1be2680025cab74c9a6c8a888e612d5f4c4d1320c7b6aec8,
0xad8612a0006f9d8ae2b59672f844b86de365d10441954328d04ad9e70282b009c96eb70e9e56a60c,
0xae2b54125998e84c952b270a8001a06a0fa90e4a7024b06cab000a84611a3d9c092dd376e145d01d,
0x845d8cbcc0001d684e167edf95d30b3d92b2d4002a1cd75a1385a1a76e74cf5742ad304b9be7619e,
0x3689a5b0a82d4c03d9c092e515d01d6f1ff48df77f6821eec06f91a74ddb852b61849a0011d461f9,
0x32eb86d9be6f706c11742a1d62d61385a1a8c9db2ad30268004691874dc092ebd074a8002f2bcdae,
0x12a21041a767a63a368475c14c02a7a7608032f20f6bc3683c0e9510300026afd821875b300c04b8,
0x5b212230a8002092316c75a1084e16869db9190ecf506681a890e4a939740981b92da63ea8348c5d,
0x95e590a0c5001d376e140ba117e68587d13a1d9e2d400232fdbfa096bb003e1d78672f845f92ac00,
0x6809c498d632000755dd840c5000b546a1d459d8679f7a0a81315ae82187c01e34f1d5776102d400,
0x35af45d102385a337aad3480082187c030178cb875ccbae1bdc1b045d0c54dd3c74ddb9224585287,
0x921a0498b5001d8964d264a465d106168d2001d376e458528ea1da00b621732b747137794cf2726d,
0x8340c0000d8362b8cf1d268a82acb5734f80300c000b58255469d9e322f2bcdae368d24691874e45,
0x185fd8fc2a699266a0a0b2a6d6f50cb889a0024eaac220a800927374980d002fabbefbbc00c0a9e6,
0xae728ab00244abdf7268ae2c09a0020d8ae337a5ed469187b9db8528f0b82d845f987da703567,
0x499b6b24aeb31cfbf15b57e082e1dd6ba67455a842a3fb890c26800a15fd8fe8f1700fb8a6d430ae,
0x9a718ab8362b8cde97b700469187b9db851c03da4b9442e0b61185e2159c1d6f1b2184d9b5d23,
0x4b12f3b0ab000ab2b87d2092c2a8ef5c9537f19b8f0aa0013650d9b1d63c9edf52b8000e83150cab,
0xaa2acae274fd0f0314849d00075211292b8002759f4b12f3b09d002659c09d73a24274001f482,
0x68006ba5775c1457ea7a74d38fc1aa9a89276f1bc8aa6517c5e0e1068003f5c1402414469a770aa,
0x184d909e1185e214aae5b2ab644ddd6f5a7456d1b880a020ada8c0606a6675eb4a3c9c10660a9c20,
0x6f1b6b241b90ecb069be762c495dae823003153c76c618501a00331b7232499db8521a6d1a80b82d,
0x7616159cd0965ae6bd8727400bf17f78cb8d381a475184ddd8316dfc001a001c03da4b945675ec1d,
0xb29bd068006f9d8b025c028ae0011ab39beb14ab001875d9b2885bd0b614c56ceb14aa0011d461be,
0x6c09d0001ac76d42e236275c03da4b94567075bc2a9ae2addb8502d18621ad9d22bacc499b66a2d7,
0xbc31d74af2b8ad736ab40e1b69b4d34a91c6d1ab31abaaa2640d0330814a5329d7cdd11d4d794a42,
0x2824aadaca06c1090dbd2758778dddb891cad0d39b49d001ae2757fb44b80180899ea369c9d002ef,
0x9a6a469c660013c565d59b73b6298d19a02396e11980061d8378ddd6d93cb10612a800469261845c,
0x275be760aa6ba57972592e17fbbef0c76f2b00ae914da018080eab6aa061091ab4a94333c8a19896,
0xaa1ab4a9436a89d9a6a469c9d000969888646d177cd7ad6a0f67c9d0021486a8f0b82d84617885b2,
0x886239865b0b72e86c52cedc333d2a471abbd8c6312a5d5434274006959965c52148006c8060e808,
0x396e1228007a0e1806562ac005645222a62228008866196c2dcba1b14950cecc6bd1c32a8007689d,
0x148006ad2a50ccf2198d45d0b27400916b605c9d4f0aa0183a022a86ad2a50ccf228abbd18d42e02,
0xcbe1185cb85feefbc31dbcaf3ad6c0369b6229d24f0aa0183a02a62148abbd09daa008222bf5405c,
0x6f9d81488a78cb84f2b8315cfc02fc820520017f61d76c75af6eeb59652a6d8cf5cc8a001ae95e59,
0x301ff7e6166f9d86b9af5d1d561db7c02b5b7dcf06800700f692e5159c1d6f1fd7fe3fa0866c551a,
0x19800ae007a742412ecac18228ff4d7f4660011d4dddd31691c01ccb7c520001aabdf71491d46137,
0xb248a002fd82300c04c532d1c4f1b676e14a3c2e0b6117e446a4c666f706d345a9804a92c1d03ec9,
0x4f0cf76e149802d2a8003151c4f1db8528f0b82d845f911a1f22a601682059edd2740012a4b0740f,
0xb8ab434d6e148007625714866bf31dae1bd5c1b62756e2ad3c2a9db22a8f14800775cca44ab0011c,
0xb2a6d6f4d3b885200052469db8521aa3c2e846177e5dd87d1c69c0d59dfd1863f0a9a64985cb29bd,
0x1e32e0526b8c095dd875d1a76e14a3c2e0b61185df97761f471a7035677f4618fc2a69926170a0,
0x59dfd1863f0a9a64985c2824ab28106f576bc8da19a9d0f03d545583bcf73cd2c034000502098066,
0x214a3c2d0426d1992d31a95a8038198000d0c9a08660011a461db8528f0b82d845f987e9369c0d,
0x520801980019b15542992766d0b429a6c340cc2690d4c2048452866000cf3192aa55ab31038a989d,
0xbd02000282a04280a0000d0335213126098001d573294199d291699a39db850340cc2d9b4cf2754a,
0x3685a081f959e1fa4c452a737b76631991c33c280d0334553174a45205481ce9976e14a3c2d2626d,
0x901785098000340cc0645531b01d2916c1204b3522991cc98001bd5d9aebcaf3302579672f84617,
0x5300f002c1a6461184000f4cf9b44a92ec003e4a01822a900f0011c0f623260a9a91677f63f08aca,
0x2662afc886a150024000d0335294c210610021486a8f9702d885d503d2a6ac617480b0fea90d033,
0x7f63f03f15a65d20243d88c17a90340cc06532c81d484484090002205eca05c004a9ab186a9aa00b,
0xa1f987e9369c987300959c452a73798c66756dd03c2d0926db04cf74861024008531505e9b03c00,
0x84e1698df9476191144a945a759da66ee9c7f63f0642631a8c508a003c006baf230259cbe1185cda,
0x3d1c4dc5e05d67114aa768d885009001fd7fe3f864d369eab699bb50b2e17221a8c9105c0075610,
0x865db851f98442e034008362b8cc1a912af7dc525feefbc31d035d8082b8ad5b60257061d6b5cdf2,
0x86a8f0ba11ad142b885c04400d1aec05c006b9b1884c01ad815985d92db804400bbef00440f0021d,
0x912af7dc8b034c269e2e046fd820df4430059d7b7f5ff8fdb8caa4b4742a6fda651c174f1db2ce14,
0x8fe176e5161b9a7ac8cc980a4cfa2e0800006a14c553c78ca4d0260ce81a000a24f1e31c62206800,
0x7fc5f341d86fa5906b4631655d01bc0802e1c6178b8636da640b423b92c40601a0021486f1531863,
0x451d47d60e0a0000d8314fc24001ae964d019d8108000bf6084430059d7b6e32a92e50701bf47518,
0x114007e1f54443300079674778962a45ddc7d96a0a000090281e59d1de2a9f9fc090004f59b1d665,
0x90450d8314012748479114000a045148757448294845001144b0eb148000cd6a5b4707f914484b4,
0xb39bf08da726ecfb2ac4acd2201c212489611aa6a9c19a2445bc6f2bcef4bd6f7377335f0e108c00,
0x700f692d7b6e0450011d46234b904c761be09c208b8716055f598d9340a4869b81624b45a729644f,
0x70500a48e339d6513c00ccd7c5e0e113c0008e1486ca457f2218e174886e08c000ba1185c2308c00,
0x5a87d7522513c001499b1d5144b0b43c96a895d417400479213d4520004f0d83149d241f44f0004f,
0xb39bfce4c324a17b3ecab12a009407054ad14e43a9aa70668ca244fbcaf10a05d4f53166c752d12c,
0xa0360c5271487909000174280a0008521bc54a445a7257e7169d675ef223445f341b81624b44a59,
0xce5a726ecfb2ac444ab301c212489611aa6a9c19a2424bc6f2bcef4bd6f737580ccd7c3940900024,
0x3088b182588d2e4b942313c2e1c427846176055f5984c364d027ca4869b81624b45a729668fb39bf,
0x4746f03000033095730a2fc9a0240fbf17f0441a6c62188cb72e255ccb406f04547518761be0822e,
0x580641b2216c40c0000cbf6b1575686fe4b6e17b441603ab0d030006c4b66ba215817995c6c27a11,
0x6074d06706c1d3cc20c506800768d885019001603ab0d04400761d75e40f00231031ed720f1474b0,
0x3a0230013c315d584e165a26312d45080ba1289c22a4ba301d06ec908000511e08f5a769aab08000,
0x6614869680b82d85dd59d42309028568e8188704ec23000dd381620a0005955e37424003335f980,
0x8ad2a471ae316fd82168c054532c450000c8362b7b40f95daebf60857411c030132db60682078dda,
0x475d7ccb45599b8bde4b375bfccd805f0e513c0076257116312dab1bf568441bf92d7b6e04c0020d,
0x7630095e086b8b68ac4f0004c58011576fdbcaf3bd2f513e0d8ac0f6ba5713c008c5b1885ae1b257,
0xbe9e613c00bbefac26f1bf30a2fcb9469168a42313c538362b7b423002317b4eecc92214c0013d79,
0xb2d011600013c4ebeb09bf30a2fcb9469168a45303053002f013868138008362b7b51a77a1075855,
0x3058130b6c0208030005e5600455dbf5ae6c62195c6c75d1dccb401be11d15666d9b892dbf5a0bd,
0x3bc4c001c0128b187660aada632a3f09ac6170a6509f72868f1280013afac26fcc28bf2e51a8a631,
0x3d546148001384c0c44c00043229429805c8fcca10c00d29bc8745d00195621863a04e001434f553,
0x6800414dd79ce0ab85f0005e1d59b9953b75105374e0ab85e00146504f5178000d83114927490ef,
0x12a4b94499076c9b101e17443a3df7272ceb9660340ca8fe9fa945c104045084c1485e17d6a5b4e8,
0xc044532c1a6d82078dda0661486b085a02e0b61185dd56f545c1c4b119379d6b8c129d2e807a2405,
0x678baa2020000b9ae2576f5ae5d9e33153c07800beb09bf30a2fcb94691603e576bafd8215d04700,
0x7582ecbe1486c556b9dabedcdbf56f7ec6f8f441679a7082884ac658ff100a841001234b93210400,
0x10d6f232fd8823b6b8857c25d9e043001fb1bc434ac430023b4c9044c2466f843001d7079de84217,
0xba1b156fb73443129fb1bc4c48c2082e152144300310945c082e464c84c0016f232208548512800,
0x128002f9a090c4c0012a471ab7328ed11d2c8c3faa5e56a63c7c5147ea27815b01280077a1085dd6,
0x23c832353045c0003d2069d54142039d26aebda78181480097e8b129d24f15073020a342690c81,
0xbca640aa57369a6adde56a44a0ba1185e890502690ecb09452471cc7768e7485c80e0290a276c02a,
0x2384a5b8c6541a8246a3128006b9ab97ea902c4a002fb2319ea044c919f75bd821b05a7f6218fdae,
0x148115748e246a314800762602809ca3052001fd8fc2c1295d045d87df2f9828c6b88a5c1b612800,
0xb081b640400299a600a02ec8aa404010005b96b78d3c7306305e17a66984a82e12817000a6918be,
0x8461705026a92cb09ea56ad2a0f6987302fc4d363fc04000047311c4f1e374896916a40502284690,
0x5b96b5c1e36d13c4a9dd85c6e02c001b05a88664149fd7fe3f05daebca57760115748e0125f9882e,
0x90ecbb643809ea602c002e82ac270a02c6c1680488664149ff05ef2368040016059dd815a5095dae,
0x1ae6ae57761601bdff85ca664a46929dd3501706e43b2ed902e1b0e025a980b00250ba5b405c00,
0xbec8c089ae95dd85bdff2999291817929a090c1b0100082182c00220000b5addd85c6f59edd15c0b,
0x81f0e00c097902314c0c8362b8cc1abc1cf104432e51a45ab86f5be2be1d0111d4dcb2aada65100b,
0x3f206891b002400d132388de56a4fc81a246c00b001a4680d48febb1940ea06a704c090000100a04,
0x8ed577d1f288c3aaa6c86ac32024001bdff342118ec142319e5c68ea35a30240b97c2d886b7795a9,
0x6781c5c429d11a36dc130c2a74f012102bd030006396f2300b0020d8ad376b9cc95dd80256f230db,
0x68f96747965998d5c4805c00d614a5209567c7d8b63e831ec068004487ad12890bc3c4e0170008c,
0x321d8f44025a4506ad2d01d705c09001b76d98f06800b4abd07650af018b2c268fc6505dccd107a,
0x24006c5b988df402c002e629ae0096c4b68c62188dae6f42d8521b95e6102c6f7fcd08461797c14,
0x77a1085dd60ba1b5bde00300036c9702c0046916475d002577230db02e3b7d1f288ea90edabb2032,
0x8a6b86f41a071d2d033606800af41d941b55c4db21c83070008bad88c4170020d8af1d8edae02d77,
0x69130919d06deba02400031b188c176bb119841a5df0f0300077a170b86f86d2b7822c8f60b741e1,
0x30002da311600c002fabbefbbc2f2368097340c231775c5de842177582e86d6f7806f4ada26724d,
0xa34809067c7a81c0021b9902d06800d25a424e23a74acb26bb07408af00f002fc0320d8ac0f6ba57,
0x400009d57565b02342308c00708fe08d4c070342068d09c0074641900d767e0508c005312c0d19f,
0xaa0060002d88423a3abd076bc01808aa023001d25403808ea808c006adac5102700243aec2604283,
0x97c0674b230fd5070838aa0fe5301c0d081a34060028eaf41d04a50af2a7062cb09a3f07e2101808,
0x6dc2701a43916bbb40100981b8fe5074aa7a0ebc07e21689500566d0294431262a98880180008e14,
0x761d758011574061b221239b2a7dfd919a4246a1018004dd1d7306f7fcd084617bac1a051dd03e46,
0x795a9319dd061b41726db5e03808168521a6342e8443302000c25695930a2fd1a458b968eb895dbd,
0xba1185d1c050d8a9e7503826af6cb0600a00150021cd1d13c020000828da29de09881add3cb2d2a,
0xaddcd7782001800795a98322489dfe028007f63f0280890c2c85dde0993ca29cc0200074a8ea2dcc,
0x6bec09231775c44c15a4b9412e4c1a3678ba78681ae25704dbd761d75bc6c8840891b160e80a,
0x38006ac320280074e45021cdc4e61250080028e20dab0cac80ee210b61476e126b0271fc7b48008,
0x9d00b8751a459b2886237cb199842dc607bb200a20ea874b234f25f221504b439cba43a002b8fcc9,
0xb21ab0c81200039c801000243916c72f9d2c8c0a4b9508f6627c80baa13c2200f001695dcdb02009,
0xc4e1d985b202c00049164b80b1fe3db21d20288302c002e812a36880fa23779b287412000351eea8,
0x95e2b6b80f0000bc270a2fe1d468b995dd85800f4763b7fc0b001b21b22103c00024db03c1002dcd,
0x49d1704a45b1dd21d559048001fc4dc4f577be8e67da153e547441200309c28bf5751a2e411760b6,
0x4800a3a8d7495020551200844b12f3b41400243915d28f53c7f63f7328a0b217098130019865848,
0x458b987716ae2576ddb51edbd761d75bc6c8843a048131fc147313c4d9d21cebd062c21c927478ed,
0x20d8ae336b85601a50049cd77a1085dd60ba1b5be157ee3d82dd2915b5c5a8e1fd201ec120011a,
0xbc2f236813c741203c006c62104cb92da295bc6c04c0077a1085dd60ba1b5bdfb1b2297862f52413,
0xc494d05000c0b1464cb8048001b1e18a40e0020d8ae33c75ae0380b02c005dd717900fbeaefbec09,
0xc5dd0c668d0d40e052c8c080a64ea8042430482d0acc286e3f8f4cd7ed16024008a412048001e87b,
0x1806001b124231d0a236b8519860a04000beaefbec09bc08cbc8da36c0b6c417c462188dae0fa61,
0x47c090020d8ae33c74086b80800009c25695930a2fd1a458b98a40cbbef0bc8da0420d8af1d02dae,
0x2f211c6ca5030001ddced62408399f0300073713985ae6bd3573074d000b0028d20dab02ac81e87e,
0x60100002d851db8480ba3483025ab6b1d054d402edaa73c78985222180c4d119c9df06658b8c9d9,
0xd007eae6c36ff39932b66e25006012001cd7c0838d236825ac028b84987fae6c36ff39932b66e250,
0x886230f80c8a658028097340b2a20903406001d02ee610431320dab0281273d408e1ac7d21902800,
0x92df47ff526e16073d73761f78986a34e3f0200003c0679169beaefbedd3916f0bc88c368db021b1,
0x7e4491d889a18071f22602400bf6fbc25695930a790bf469162e6298c490d0b475d91d7cb2d6ff2c,
0x86de08bda468a4d02800c270a2fd5d2e51a45a2904631cb490d081d761bdd4b475ad1d95c9973df7,
0xb86f86eb97ecc78fc141fe438be881524d195a248c08001e174231ae1bd02c00469304a1de85c2e,
0x575b804703a8808002efbc0085dd71615e46fe4b6e303026fb82022c056f02d1a4c00a735de85c56,
0x85c2684e757540c0011d4dd44756167e4478eda368aaa02400022fac26fc5f5695930a822fd6fe4b,
0x6540d4f1d531616618467a907392b05ca547f80d001e30644e6240d002432f942b4049a0c5b0842c,
0x9809c04037aa03149db040d073be9703c004bd241d4100001933c5906b54674ef8e67645dfa03c00,
0xa244b11807a740700005a729f07e2103ee676819851890ba1132a602728f280a15080f0000f624ca,
0x81412002e691dda851b50ba11b940f10a8f28542110beb26cb0600f00281272637553c76a140ba11,
0x844a106142b24440480003c12b95a26d60b03c000419f0dea80c5273cd073be468c26b485c97a1fe,
0xc52741e309ae01050000513c78c12b4c5004800754c586a63b4c16062c405000769e38528fb4c2e,
0x6c00768198521aa3d890b82d84617754a17f63f9d542a9469096cb06000689b5874170019f0dea8,
0x4bd240403166ea90613c7561686a6311816ad8a70723906df303c0041ca39ac1c00239ac2017aa6b,
0x8c26bc69f3060008421686a6311816ad8a7050c128e6b0500045e397ceb0771d99ac140000f051f7,
0x789e79ac100000f54c3166ea8aa4374bc10051d54f152768198502d88675062399fdfa03c00305b0,
0x9cdf5060003066b052140ba1112c4617c14001da28d3c98dd50500049c3166ea8aa62a0ddf34be24,
0x85826286830400003c100519f66d2403c000512f4662d061da4f1d53ae635089c280bea30140021a,
0x68cf05000315e34f01200012b95f70400090c0c2f9f7508107553c76a14a3c2e844a10300084213,
0xa748f05000034140d9adccd7e7b0ed41ce495241595fe0340003f335f9ea41ce4c9e54594e87e989,
0x7561084c14189073053b050004f1da066146242e0b47085ce89d53b188180021084e161884b1191b,
0x3053b611c53831b5b46d33a1706862068000a0245681841cc17561084d3b18819000360a02456818,
0x5ca54061fe7561084d111881c001c53831b9016d7f99f8301c000197381a068005d56a3801b00107,
0x61d58421386a631889c0591bb29fe43c156268c3a0be6113b509c5788f583c14000777381c610e4,
0x34140580f0a0240655a055170140006f270556d5c8dd05800061d584213188150001406c1a07024,
0x5f564c2a08bf4226f4bf575d72e51a4581e04657a884532d456d809158ba92e5001c0505c0c04012,
0x6bc05001d7079de842177582e8521b155dabeefd5c5855bdbd7eeb88f5e14c00a13007002fac26fc
]

private def ch_2_2 : List Nat := [
0x5acb878eb86f5855c2fdbef095930a2fd1a4593c776171b92a6d2501591d1bc57582aa761a395e1d,
0x1406020060000100a0481f0e00c048362b8cc055a577beafb79afd01805001e413c060171d01d6e,
0x4691647631d440900309c28bf2e51a458b68c7515811d03808002fa370070000100a0481f0e00c04,
0x34006c621020075c413025de842177582e86d6f1bde00292b7840b8c64c721b89420b6880c000b9,
0x24002e51a026298c5085d80b5934202400010065a577beafb01efd01c0077a10758555befabeefd,
0x4000040281207c38030100501807790097780d841d6156fabede6bf740889713a57602d30028f4,
0x40281207c38030100501807790096c40c88408be9e6
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1066 91 0x400000000000368000000000bfff000000000037be000400410400000410400410000010000088040240048800008000088000400c0040080840c840880806462500572e5720000010000000000000000000000000000002030000010000000000000000201001000000000000002009300801b12079000000000000000000000000000000200000000080000000000000022000000000082020202802020000118010848b9308800104000900000100104000000000144008100000000400088041010000880000410000011100c000082c800400d908c000000000810810e59700000000440451000000000110c492c92419dcf0040000012114900000000004000500005aad2a300413019a008c00080082095555455540828808b29dddd9dddc0a2802482d99d99dddc00000000091151155544444444924824b24928820924922977677677ff08888888825000024861964944925164961abbabbbbaabb8000000000000000024a20228000000a00000000000000000000000000000000024a0000800000c20000c00000882000800002892c828b00102b2832cb2dd999dd85988d98d884c410011504000081154400cd98d880c1d191554594ccdc9cccc4ddd8d80d9919080091585140d908400019181800dd5c5d4ffffd1dcda3f8ff0b
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xbe4009aa55122f800120869d9bdc006f1b48b2f60021fa84678daaf096096c51b776780d837512f5,
0x7c8057aefd001d97de0579a04756010cefc0019c6522cbec00be5eb7dc05766fa001f2809d5745fc,
0x1992b22e015c1c00007ad12471e89a9962a22e7c9c1bfc008c635664ac7e60c7aefe002f6beefc,
0x75e0ea3590890c44707d1c2012e9011a0759ca5a7744210d4ac0800bfe38c022d684b38b8056eb01,
0x6fabb1b218c0d1c2cdba8bb030007d1c0ae80668755dd404759684210d4ac0c008b46c6861884de7,
0x9a86c8b4ac8b996706fcc0c00c0e2dc086c861951a267c0c00449011f601757040019917afc84dd7,
0x937080012f450efc1c00185c18bb06001eb7a11c9a8a88b996706fcc1400c05d9c13037ade88611c,
0x1060982c3209e367759ba7f0922a5c1d65a1084352b0a00122500efc24000fc4010549104000c02b,
0x75e0ec16296fab073f064707d1c0d28070a860681d672969dd1084352b0a00308892bb6430762ace,
0xbfc0079c6855e676570a00234bfeff002deb698db7edbb86dd370da3670343d15c2a34bff03001d9,
0x6e9c18baff0010f456ff765d7c160e8a5bec191c1f47034a01c2a189ab08656bb5519d6827ac1d9b,
0x81033c2c0075dbeaef05002e7c2a6a6555455d713ab03002fdc0effc05d9c130a8626a35996472fc,
0x77678c3400b06b806d44000360dd440d8001b07989190c2d0775ebb2c2710f43e5230c001d533e01,
0x52000839440bed39240f510006409689256a38c48381275d07756019642f7324903ed35118a46c36,
0x52b0d000d182441c361f6c68e04148890c4839d741dd580659731446283646e78775440003d0f948,
0x891be75cd0642b09261f73c0f6c5abb16b9a891808dae920441144652d440007d1c25a9c84210ddd,
0xb74dc364dac321879de81a07599e5465702c351c34544826719dc41684b38ba36bf213ac41007c21,
0x1b06a93050c00110451194b11800b02460a835000340d5da50c34001d9c1303b7ada636dfb6ee1,
0x25d489594b9fea7775f40002004dfd52c00891489ddab50c0463e287ea2b76143000047d1f676004,
0x105957d19089256312b1704b38b5f29c54b6a4979fea7775f40021fa35b150cc4ac5c12cdf29c5a9,
0x6fab651db06a9178ddce7d8000118f8a1fa8add851c000e83b0f1470f000861e71a0753460999f0d,
0x6b94382e4a774344ce5e10d43001b150d43001f41b0793522482590520419c677678b1016b132e13,
0xb59b921146bab6001ab45036a85ae0aab81060b929dd0d25e1084352ab60022451d489ddab6a914,
0xa2e540501cafb020021f50cc42ea0e4047f812b69de785209989ddd95a7d11995a354ba2d9dc367a,
0xc0841ac4b38b63252d989a1dda2d9d66e7146c967d8008260b9106e8b9dd04a2d9ada02667d65410,
0x105b09ddaa45e3773abd628367d8008e1f64487d1c0d67f601861e7ad99089256310ba839011fdff,
0x82d44001b96c62e8246ead800b7ada636dfb6ee1b74dc364da7d9eb4491c7d079352248254764148,
0x628364d678775f6001447db03449eb1f4d67f6188e23a79d575459564de39f51bada1f6626b26497,
0x765d78a5beac03c73e4bb34346283697a78109dd10d4ac08007adee7a2180c6010ae5b0d24b0f2bc,
0xc4000105b0af5178ddcec3c009c6720a14a000431094a108008a6c57062e0870e0022489c467da34,
0x7425f0d1cb92d0326c9b0021887de7c48006ab0fc44008260b1eddd470427ae5e8a4346fa4aac03c,
0x6289b827108d1eb7a11c9aa551ec6e8ba4404144001d975e0ec431000041c46bd0103c63e287e9ce,
0xa3130007b1b8d18ba449aa55043020014443d15c0edeb698db7edbb86dd370d936b0264148c1e77,
0x8919087d43c5c007662948dbe75eb0c5800c51d9bf1236f9d7ac315001f9831ebc50006719e8ca7a,
0x6f2328d8bc09e18abc2562a6f0db1700302c559c679a9c4e1899e7a79de81d5951c25ac5a3ba9c20,
0xc67141ba366f21c015ebc6800766fc405d580433811e684dd76fab0c6400671a18cb1800317bdd20,
0xac1d50f25991834c30008260b77442978349283cc5f18c6b02c51d9bf30c861e884dd76fab0c0800,
0x1bc70636c3000c630cc51f41b0d68c9f26f1f4001d9bf30c861bc8d9e81a07570613c35d76f90b,
0x8ef1a7767fc6c9b62836c68008925652f1b002a7509b1c49908925652f1a001fb7ade8861f2c4f17,
0x62836c70007a0681d716c343c42dd5966460d30d003176f30cc51a967b13862679ea6f7a1951c1ac,
0x30d8626a95713c56fc0f1cf6f1be8b243ae80f1d01bafa73c709b8901f0c601b10b87ad0b03c00,
0x75f49ba78c709b95b1b05ebe94811c3400774427d0007d31a7652375e0e03f0cbf229c4e187a00f,
0x40718c2dd57f201bf319744331f6046f30c8b2328d83c79a1375dbe73e0e91aba90ec40d01b97a59,
0xc7714c321c015eb03c00673188c9202f2af62b1c9de789bddd6769a46c288609679ef5c740076520,
0x9e99d551930da9a9e1dd0d800861e755d9564d9899ef5bd400872f77af18017020018dc084103f0d,
0x64e67a842582598a8a6b2580f003026f30c8b232c51a14807f2f204abc360a070bd50b8ede60d800,
0x64e67a842582598a8a6b258360000fc0c367652040718c2dd586201bf1e70ce046f22c8d95733995,
0x99e7d096096b2779e1dd46db125b12bd4007652040718c2dd586201bf1e70ce046f22c8d95733995,
0x370d93680f03c00c0c36c09bc8b2328daf50a27a67554655939f69a6b1dd9e0360021879d5765593,
0x8919052277a49ac510001c8ce806690c624c709b510007ade63f436002ff51036b7adab7edbb86dd,
0x5107935a2487190522776b1666d2fe51000bdd201fe040da308fdb48d5ba900278254442c7d8042b,
0xc78008260b096822549c92095002febfd94870057af1d00230555667b4dd36d4cc34006d2febfc00,
0x254001f6011c905348951071ec709bae22407c95002779e26c775f46565a076b862a9546f1b25948,
0xbf144001448630dc76f7481b48c6351fcbc811ba0da40254fd33a696b31ca08258244126e24ae01f,
0x48f0b50c00c781f8392375f2000155598de374db5331f0014417a31c78008919050e1fc74006d194,
0x512318d7208914764143523129df1c6a89b82df4978349283c6b6b244d1763db884a397621417507,
0xb32787753564e8da3896b3000c709bb32270f046922cc0007935a24471903520952277c709bc8400,
0x8065a755f441e7875db783b1c26eb3311cfb3acc0011c310d16ea0e75d0784dd5805a9964330bdcc,
0x4d58a64ebda343c6422792c46b3000c709b89ebd1183c92c34965d541dd773e0eb38c4c8800b307d,
0x321861e77a075c745e8c66bb320982cd17d11c9687db3000106ccbf1a9c8a78775f497a5a0d07d,
0x9e1f497a5a0d07d47061ad03c92c4689d90523240031c26ebdb35cfc8c008260b345f44725a1f722,
0x4725a1f5430004126e2489f23119f6c8c009de787d25a0c62464148c94007a0758a5b7c8841c8e77,
0x82c278c9dd7d1359699b0c624aa590b300076543c12cc48dd783b248626a17325c73238260b1edf4,
0x4125e21b24001b125b12b300043e347ade87ba184726a2a22e17325c72cc26e2489df6119f600209,
0xc8b2200041b33249e1dd4291b7698a64ebda343c6422792c46c9000c709baf6270f04692dda0d10a,
0x9af2482ddd7d25e0d24a0f327641487d80089ebc62b2662483012126b727001332509844f2600075,
0x968a88d47d6d1f2c84007a0d1c52406582599f1d002febfd947c8057aeff001f6c86fe861e7c745e,
0xca26a96c5c0d32592f1c0f2bdc9400c74d0937280019052277c709b26c008260b7d31d9a99617314,
0xc7d437d895bff211049b8922711b25862567a1fb6d2318d54b6ea79c5196254000c6010ae041fd23,
0xc9400826441eb210019599d9d5d15a39df6001e71d551951e150c00b7ada636dfb6ee1b74dc364da,
0x7edf27af2b001d95122c8c63566c1046f21c972935b0b2b10bca80048d4075e0e32b29001a025a71,
0x3c72d002ffcad20a0a9cbdc7f811ac0a1b48d6789ce9e6e8ce271056bcd29232c00196c50a88d5b4,
0x7f6001f50b949d1cc400cbcd643d15c1f30000d3c9609c940047112cb72f002329e828cb80046d35,
0x46f25cc32c512318d5d9a5720cab3248101c2c0f00196170a897731cc8007854e3b32aca80004c12,
0xccc00c3318bf32c0014418635ca80048101c2c95001db03c95b9d557d95455d9d79dea86267cb99b,
0xc731151c31805d5c210b34b340022451d470007935b0b8910b41cd4825d783b2acb155599916cafc,
0x1b06a9178ddcecd400b7adab7edbb86dd370d936b1fc4efcc31bc6fa328db2eae827824681d273,
0x9cc008650e6af3400334556e7a8000c4efc6f1becbaba1a0749cf367aa1da81ab9cc0086d116af36,
0xb01d7cdc00cdb347a99855ea000095ccd2375e0e9cea0512318d720892c01d269cd9eacd19066157,
0xcd2a08b5ea68151569e37f600331df402a0001448c635c8224cdf34a8190cdc009b2692a1961d211,
0x6422795abc118187f43c0ce483412384f18cdc006f19cbf339002e755468a826f6f19cbf33800336,
0x642240101f6326b4908e2350dc64007a337ce2deb6adfb6ee1b74dc364dac7c68ce6329ea6fcd31c,
0xc6400c7f39cb3188b2fc8471975dbe73e0e0f246ae9da0d01b3f100b15dd82c8c9e04197b34cd6c4,
0x7f2010ce040d8cec66a09e1dd3f1df795519cc00b7adab7edbb86dd370d936b195131e8926964334,
0xa82787761b44719bf6ffbddc76d22c5d19bc6400557026f1c78b17164f19001d99ce18cdd20405d5,
0xc71dd82d908904107eb8cdc009e269774ce86cfc4450571dda629b74e6b2642270f04692f37002e7,
0x364dacdf0dc0b0c6f314c61202f2af62b1c4467877719002ff482f71fcbc811b48c6356eb37cdb34,
0x959e81c0187f63b9fc20cdc00c5f187c8057af170030c6f3149bd9e9bc00c66deb6adfb6ee1b74dc,
0xc71908931b07c20806b82e02b41728c7400c3717c31bc9be32c5336cd1acc619ec4e18775908927a,
0x9bc00c5e6f9bc00b7adab7edbb86dd370d936b37bf6ffcae6a7a31d825fb105b48c6359b2796eb34,
0x65b14c64005515766e32795fe811a077d1f5387e9cc009cf19c76e7a826f556ffcae6a9b1e86d1fb,
0x9b19b663195563a9f1eb7a21847328679f26cb1d82515353370029da6c28ca0006c9af92b1d000a8,
0x3f11176b37b7adab7d8ab6ee1b74dc364dace227af0460f24bcdc0064148ce000b9e7364e2c8c635,
0x124b768344008c9798c4908d4a90d6ac8e875e88d2381e4c49aeb117b0d1a0b39c73a002779e1dd,
0x235104352b3db3b00337cdb34a82deb69ea7760b6422489edfb6ee1b74dc364dac704111abcc443c,
0x92ebc0f33b00336cd31c7760b6422489ebcc44ba3120e1183c0110192c7f76a484002d2325a63124,
0xceea09e1dd3f1119cd938eafece800b7adab7edbb86dd370d936b3b9de78ce227774463f1117698a,
0x41dd57f20177c33811517973d0020eb001fcf000358708629d1a33b0033a43d127ac7d35a0186238,
0x9de78ce227774463f1117698a92ebc0f33e002a09e1dd3f1119cd938b2318d59b6615a47cbbcf1d7,
0x2325e631242352a435ab23a1d7a33f456cd2166f000799af1b17a68c7c701a11c9c4c42ceb1cfc00,
0x76704cf6deb6adfb6ee1b74dc364dacfb36cd31c7a9dd82d9089227af041c44460f00492dda0d100,
0x8a7167062e73c1fb0b3d00336cd31c64227af0460f24b768344025e2333a000380e546518009bf3a,
0x11cb39ebcfc008922711b3f7a316cf5cfb12c207f3d002180c601c202b1aa5bac0340f24bcfc00,
0xd0421ab8299a27004423afa6907d47c3db06edb34fa2f73a7000235a3993d04001188c92e5e0d340,
0xaf4196d180d1ae92f420031fcf59047e19439b162abd0f1cf90f3f1ecc0d030e7a25c0cdfd96886,
0xcfc001ec61d09908650e6c741d08008922711b427a2296deb40f34092d0076b420021887431805b1,
0xd091c7ac7d34a018a5b7cfd8a4399089227c2218118759688c401da92c3cad2b307e70002bdcfdcf,
0x8f5cec3c004733f7ac7d1060982e29c8a4a0ca04109b70f1e596ab217193a3342001ea7760b10670,
0x6c593af741a643c7960490e4b0cdfd0444689e5f6430f0118f4e1fa249ce72d03c3c00c3db06ced2,
0xcf43c73d9092c46c39e88625cd08b18ba360859baba9f0a42900328cb99bd0800d087b186098d441,
0x105b16c2bd5243c2464b4dc4626a5f3f8811ec00455d783a7086cfc445da62b0fc7f10105b1cfebd,
0x7a19984e7000227af0460f24bc38006407b839d741f0b861e81a21368632a6d9b9c0003107b82547,
0x60aa9a2b30021b3f1117698ac3990ce27047119cfcd686041c8b0f002701ee0ec7dd741f0b8626b,
0x861d7cfc7562a5a4399089227958462310076a4b0f2b0acf1f1c1be9a2fc04e2d686b30005e8b6b3,
0x75d0775601964330bc349230e62b10011894a88f24917964006c1ad45e10627100011c4647d359fd,
0x9640076429c3ddd82c41ace596433847e194398aaf6700f034d025f0a400892271e4c48620e11875,
0x1fc338044641e5f2e9476c1492449a4dcfe2070f000d135218acc002b0a8a5a70000b12ce32a6d9b,
0x9670dbfb2264e8e7ab0f3f0777964da3800768343f25fd033d002fe9c193c88007a8fc769e58124b,
0x47d0e62abdc383ccf70f0019047e194398aa3a8e0011c8e1ebc3400ace09105b1af43ccf47b83ab1,
0xa3a2711b2262911d0e4bc40046252a23c9245e8e001da0d1009788cd0c00af70e0f1dacf500c8800,
0xa3a347a1dc86290ce22489c31804460ae5b0d30e92d8a439117a9dd82e1d259ae46029002b382441,
0x8042b7fa0496cfc77d51538b91f91fd10007a9e35465b002deb6adfb6ee1b74dc364da51b3a0a70d,
0x10e445ea96dfd80157545988b5df68100568ccd1c00d15579cdea3f3460019366231d14000c5fd,
0xbfab38267c24f4b001d975dd541f4a001fc805df0ce04545e5d24007aa5b7f557331938b15a66f48,
0xd1f4647f483f27364e2c8c63566d5a2ef3cd274ac374b8d1eb7a1dc8627cd09ba39df25d19e0a400,
0xc5f4d001b4651fb7c9ebd3000b9ea0d1f4647f483f27364e2c9a59b19d5a5557439e7c00029b9ea0,
0xc3229bf1e886313ca800d371fd32359a4616ea0e1d2b87ec417ae4a7c83c6b9a8ac93c1774e0030c,
0xc7f398b2328daaf1d01b9d31309e09bf3156c5c70f1cf50a4b7ac46b17150034e7652375e0ecab1f,
0xd3c0092a4b6c44111ab897c1f51db052491269373f881d38007652375f15512318d669cf074c5400,
0xbfe8ec7f14c628e0032ac57146a34fc7d9cc4eaf9d074c5400d32318d6691d33cd383c6bab24f05d,
0x1d34e8d6af51067c7f50000fc76b0ece315a39d9cce189d26b7a074abc67c7f1e666c084dd7c5400,
0x67313abe741d035001d9d4333ca92375dcf83a467550b7acd291f08b00359a54406ec50d4009d26b,
0x45c290018a0d59089f0e76b433f0350011f867157760b1070faf7380f33dd0035a3b2ac51a8d3f1f,
0xd4000a67cb7adab7edbb86dd370d936946ce83543911642277774382c46c3a4bc40046252a23c92,
0xa3800768343f25fd0e47002271183562b0e76b433f246001117774382f0e92f10011894a88f24917,
0xaa040a80076704c1000a3b087649540674754ce806040cf08002ffc7f02c3318c5308002f74e5c7,
0x1ec00c7e3a1c06e8b993a7c12a2c8a8a87f3ddffa9814072b53dc00b162a051ca982a60422a0002c,
0x9af04c347b8382aabeb866c4121e0982e4a911dd1083c968f7bf9992bb002b22e64c05a642572aa8,
0xbf80f002deb6adfb6ee1b74dc364da51b3a91990ce11f8650e62a47c210f449eb1f4d67f60186274,
0xa7dc10960946638b60d27481f91547c40290000f9bc291ef479f34643d12c111f7af483f27364e3a,
0x7fe031f9df5462a002aeb1423165ff3dc00c40046258f4351323c7b0010f449eb3587086226b269d,
0x8611cd08b12c29f0a2bf08c1a81200795df546a600218957421467c00068a6da184cd074a459bc00,
0xb16181a26fa6f10151479581f02eb1c2000d0b440a19e51e13c41d26fa45afc2f7f41ab14007ade8,
0x9587b02e77b1400ced1c966b38269fc22c5862771a26f1ee9b95854b1400a9907799e07fb0f00226,
0xa98000a6c5cdf0dd2d158d2a60a4007530f89ac9b1523b59d2d101f862d8344d0825c191649ac412,
0x77e0006ab98cd7c6d5b87093eb1400591675f0e95f0000118963e338a1d08cc00cdf0dd2d158d2a6,
0xae41a8cc00709a4011c200115b59be74b4407e18b6068344d06eb1da7645936493ddae7941254656,
0x84dbeafc2306a04801e577d518cc00860689be9b6b9a115213959be34233935b87953e545b577e00,
0x6bc19ae5b75f1c26e1b54f829002a67530f89ac9b173b471c16eab38269f3ddb25f1c28cf420a19e,
0x709416c0ab17e2b048000a63343d127acd61c21889a9da7c25705198e2d86f9d23481f9164951dae,
0x3587086226a769f095c1825198e2d8748d27501f93649405e504815746005465db901db9679b984d,
0xcee9db586886344048004706f7069f1bc007947e811bb000e91bd341bc006ed9a0119a0010f449eb,
0x8b2318d66966c676e42a56b3c1962a0a6e0b86e204aa67530f899bb546e4b96e6709725dd9a1bc70,
0x6559655157675eacb99b46f25cc1bcc5df57ae02799d17f829002a0d1f4647e19d20fc76a73d2593,
0x55d9564e6746ea109609660969b633001d47fe03361d13f62b001eb0d9fe3f5d18a800c0f0a8626a,
0x1bcbda2c8ca36bd72e0a19d5529a64ea60022a899bc8b2328da2b481011b218745fe801e733a5b,
0xc067d8e9b282d937749946e6bad998c4aa600233b16f6a99ea775579e1956b27d8cc0089a1c7aec5,
0xc4b456622d46e6d68496826130962e7484b93012002b646dab64e6cad8006e5b18ba09096b60030d,
0x8aca38010127829002e753d5b049db0a63343d127acd68622679d575459599ea68ad017460096eb6,
0xa4548c912c61bc7d6c50009bce19082e77c48426ae5e450346ba4aa980053d5f374db3794c8cc00,
0xd025e41886c3c008aa2b48101b15d17f8cfbd6568a80056d6c374db3794cc200026ea682dddbd400,
0x6769ace80095acc05e44cdc009de926b32a003147d70cc54007760b9e04126e27c72bdc383c76834,
0x4821a8edc18fb2ace22407f3a62b0e7683442a5ecddf40c6019e02b811ac36293cdc0046f37cb828,
0xbd65689c548b446c6e6810a5e0d30e92f1c0f277c9e2a001eb0d9fe3f5e0ce800c5718672fb8ca36,
0xc023a3ddc1899f5644f70023666e9f6c64a0f2bd21c8ab24f706cf7001db6362ac3f3743d121c0d6,
0x361ff9a0a77f420cdc0086cfc447367698ac3b386411f3df156a3184e4f70010f44b0d1c0d69d26b,
0xcdd0e6422407ecb62f2251b3e6b2931c0d87fe6829dfd082cb0018a6a13964224c8946cf9aca4c70,
0x245496c0920113863c9a00091269373f8812440095b1b8b454cdc00c5718672fb8d92086a3b7063e,
0x225cc9789a000f77a9dd82c41b2d0f448d61c268cdd9043a1f47f34629b1cfabd5183c91f4092e5f,
0x525b0248044e18f3dc00cea2a26a2b48101b15d17f1fe33e56ce19043b3462b3e9d1463382a44ac9,
0xace598262e8d84166ebd0f26fd39d47fc2c730001c33b9e99b4dc007760b105b1af43c92f4097c91,
0x23a715285495acb000fc445da62b0e8a800ce1904391f8673462b3e51a473de7c1a3429ae744dd1c,
0x51a46b2c00cfb0fc7311c38047698c4912a2352a0018ac3b2276946cfb116ac048758c1a1242350d,
0x342450f2bd106093451c1c27aa759bb2c00b2d90733347a1e2cfa55519cc0022a7a9dd82c41b2d2a,
0x82c41cf52a0d5467300062abcc883c51a45cf8d06ae1dcf4006410e47e19cd18acf94691cf79f068,
0x492722350d4408e9c54a6819f958187f4c6315854a8004a83551835001cc455d2b2e278a8467a9dd,
0xb1fc7fdd17510b8a70c52800892278a8467a9dd82c410d58ac3b2276946cfb34c45ab0121d63068,
0x92d47119b097d492458500318c554a0014a8d067d367aabc700b20442cce19c00730679eaaf1c02a,
0x62b3e51a473de7c7a068d0a6b9d0674dd854710b528ce7f9d119c00346598262e105b1af6b10f01f,
0x282440c9ff971d42294067c00671bc7d585001e878a554dc001a0519552a0012ace1904391f86734,
0x978349283caf5858d3304559ba7e8b67d1c071be8a5d4361ff07000ac2ad0701e9681c000d13c655,
0x86256061fd800337fdd1921d441cd067c004572367c00ce190a989b8260b9de71cb842c706c0a027,
0x7e1d0019f8d32bc699f002789dc429783492c3cc9dcc0030eaf0340f25e7d20b9ca7867d858cb2e,
0x876a7cb831805850adfe471d13c52603c0095acc15271a9c005291cc04f1a9e23cddc18b8288b6b1,
0x370d936a33c209a19ddb6370f4aa67655370722489c467331cc39da0d10a979f482e72105b11c19f,
0xbb2ed19c001c0d69d737070005956879dea3aa18cb8d61e58566d350480003c12b7adab7edbb86dd,
0x661069d61f219b6ab4b20996b924c18385307d07b2ab422c530018a64e318d6792b14bb0657ba1e1,
0x6149a0034dc50670011cace0924c67cbdea589e178dfd8025595e549603177c54278a28b47523337,
0x784120014f57ee8ba853001374a8126566707053269e1589e78632e1e5850480095657950548c875,
0x3a91ccbeb38259b25e8367c00c633919cea001e71d562951e12680089227048531e61879c7558a54,
0x58aedace097ab306299b5968364e3525cacbb2c1ba21d0005326a189546c35a327855e588ec7a97a,
0x332330018a66d938d6839e4ac02ec1af59173e13751ff980337f4138cc00862551b0d6cba2d7851c,
0x6a91a45c883c92e3c800a3ea3030e49fd6b18aa700233cbd1478dfd800337fddf745d441cef60529,
0xcba2d472b3824938cf008e993cbd1478dfd9603151ea73cae35f2e46cce04b888469343d088001b0,
0xcdff77c860320bab40b6f6b45accc188c183a7508470af91c24cac9fdd1751074a4ef3c8001b0d6,
0xbb2eebc23a7521373ebd02c87826170b8f4001146d8f246db98b9c05acbd2fe0e3c80078dfd80258,
0x785959526722312a24f2629938b2359e59b6e56bbc4f4429e3189fd2200077dfc80cb7b26e8646ea,
0x4a888c60673ca2c8ca36cba7a860b31c1e742d68745fe64ccea8412001853a8f20021d79c9a58968,
0x1c1e758aa1786542211b78dfd0cdff810ce42f4d705d48a4f2001c05acbd2fe0e220000499067d37,
0x66d5e594bb64e318d73c8740067e2ccba1879d6864d143c8f2001856f19cbe99f00236cba7a86312,
0x1584b1329fb042873e83af40ba9c009567678562bb473b26e8baaec8cc00269d77661895709cb9e1,
0xb59cf07ebdb600b824d1a9c00a9ecb4286083ad82f4bb48aa7001df7f1fe0acb7b5acb000d182649,
0x79d68874005ad65655938c6359e63379cd0589e1952a778c627f633002a7c4a896e50a77dfc2dec9,
0x750d87fecd001e7862551e1e157aa7002bcb35cf8cc00640f28d115c1dd262a1d8cd9b8b32e86193,
0xa9d625a1e1655988b65495da05aecd319e37f6330011bcbcc32860e1c24c2f67577d06196be2aad4,
0x8b232cba7aa9e561c0187f6005a0337fd98b374c8ecf2001d17510b8a70cb34008d11574a3362b07,
0x8d33c75c1200190a9e2487400c4f3919d9f0022c8cb2e0a19d5969a64d2a001374aa1d8923367cf2,
0xca5bb428f2000123c85326a18955e1579623b1ea5e92a67d158770766d65655938c6359aa7677073,
0x8d6ea9aae8771558ccac3591c8cc003ca348cc0056d6cba2ea67c00269d9955e1579623b1ea87540,
0x414d881072c2000789dc5eb01002a7bfefa0015559ae8baacd001d9ccea70033066d655fd9564e31,
0x8900c1f8006299b596aaa147d8070824077935e542860ae09c5007e22a5c1f800270d89209c00123,
0x6e828900271f97a5fd9b45076934ce42c7d139fd048006b07e4528fa44bd1da4d3390b1f6019682b,
0x2deb7d8d0499f26a18955e1579623b1ea8752a8cecdbe8f2caf4c8c6359aa769e474cf3017ee3f,
0x74cf0f242cce8124d1fc7748d430007d7f60104f082f8779764d0acf2001439549a002ed5e87e,
0xae6ad2d40850262920bc01eb82d40048ecf2f07f19a04022b81ca010782f9264814807ae6622d633,
0xc8c00699bf7e21073b1a002e4b94e0b9b010018261d803ae330020e8cc5d1de4d92472804520cc22,
0x619755dcebd0000c06e3ccc04691a654f3d001b06a91a45c983b90dccc0051f358cf1a5a97e590e6,
0xd00b5180b50007d3c9fd8381307e5d3c80042e862d74007f23d0000b3db7342ad92452d0c00b833d,
0x2d618c49e7702a146e5b7f4331f60442cce2d4000a0278240950e699d9e71d568a89b912f433c90b,
0xd00006b5aa44d17b40ab3c800d332b7ee3f8b2318d6796ea40c51a95d19d6819b99ea44507e7849a,
0x3c8001806246f4400301d01473cb43381c35e7400016459ce3575793af43002e0b8cf2011a469953,
0x5a195662799db0945075340ef974137f6000cc7d7fd0b161d1ae45291740d12333c947895865dceb,
0x9d9eb50d0b33a041fcd748f09d2c0076729d10005ad545fce7d000066cf279dea9d995cca953c800,
0x4361062750001a6714047140082e4a030069974f001ea46db9d2e236eb4e00144d334c0034c2d679,
0x26b8d42334d9865dd753af4f002da0f839b6edd0f438365364d800709c5591538bd470f839739b0,
0xe71010c0444189d4400619775d4ebd40006e861889bd6e5b6ab51b0225b7f433080628122479b4f,
0x11a4626d04409469000d4c04691a654f53001b06b5178419a69153d4c00d0ce0575615e4ebd4800,
0x915a4d5726d519a565735dceb2bc00609873ad6a669334b8d5d5400c9b1062404d5000d4b530e710,
0x3ace6559a40034ed3d0b50cce7fa047807f0cc3208dfd48f0978c5d1dd1ba944b2be44ae40914ab8,
0x452a42bd687a91bd2dba18622702b10260935e04795e6498af0007f35d23c24d7001334b89826000,
0x2d400cacb599e797ade87ba189d87e1d1e1cf09a2bd985a1ea46cd382543025ba186b188dc02bc00,
0x7672048dd783b3c084611d2692d5959d9e879e29589b7784f22bc005a1e77aa76a57327855e1f8ec,
0x7010b46cce8125b7f4332d400ce5d9cb923c4aa175dbd1d2ba2d40056d55d019dd322c8c63566caf,
0x50c006f339c5cf20019d35cb566d938b0b5001986822d35c00450b5c5f4d19dbc8db139eb12a8470,
0x4514376523c24efca51b96ccc7f6220034d19f1367a18c4aa19e9e81c23e42db933a0446c337f65b,
0x7652375e0ec5d2a46e1830de8b02d406f200025b7f6000ccc63320477ec04181b3bed44a5e6c5c00,
0x861e888800bf4f28b3205a0b564d6b888b5001e77aa184ab200016288998c80678ef13861e888800,
0x4351323c8f0017c380e55755d00313c998261d7d3a726003260df26001865dd723a713000678ef13,
0x2e0b23f266a6172fcc3976af0015d23d50ca5535c0e923c00380e55372900150558e0540000dc3e,
0x4192948cefb08004a91ba6a189ac707a2c289b0c42dd180203061d448ed4748d006e45932af12ec4,
0x745fe33aa1662af67000615bc671eb81e020ce047998500280abeaf0025b7f6000cccc7fddf745d4,
0xcbb125d9c0b091b50c005ad9cb099c001438899850c004aa9a860707a226c310b671438ed9867000,
0x2d4002bcb553eedbb9e16162c8ca36c816864d43bdaf089af17a2186772e2bc00c0d436719d35ce4,
0x7fcd80025bb09fd80234188cc319df7a137861060a0c19d6c02c01bac2be0204990d430029acbc70,
0x8b6315aef1bc30350d1bcbdeb89a34748d8b501b196d630ed83c5c18b84b931df7452950c00361d4,
0x89acb4284b1824c911d16711cb6217360bb6a540670003c5c149ab134809926553459c00307660d7,
0xa01a02683afc2691408af6af575365432954d703a684003131ed825f5873a6af001df7452688800,
0x6e62642b492ded607ed8345c1826b102e840019c7adee4dd1c889fc7fa0080e4c0ae2412c56a7e84,
0x781e67fac2001e577dfea100074ac2a11e78619c7adee889fe931e512d0a67000a1218c4b1ba25e8,
0x70936559535c0e9cc800022bdabc8f23c006f9c1a7c2806abfcac0012db91824488c0b706b1c9800
]

private def ch_3_1 : List Nat := [
0x4de18a92c2d2e5b189fd50c00499dfd26847fa0080c2b89326cae23ccb134d9825f5873a74b0015d,
0x15b53eedbb9e150d65bbd71391430019550f4564e2c8c6359e59b5aef1bc30367234c35eb7a1ee,
0xd7c1d9366e2c670005956879deac82848619b42b07cbda034deb1f4d28064d8d02b767058a571,
0x8002b04e5dc1400765d783940c1d1bcbd988c4c37aec08a41b6debec1400d15938c6355033c2ed40,
0x1804b6e64488c09706b1d340039f058d30d7ade88632f64e318d679185ba83a232f9b9429dfd25fe,
0x839d930ed4b001bb5000d15938c635d35d975f09cf0bbc24008d30d7ade87ba18a934b799fe77d0a,
0x811df9e51c419933bcc183b0732d984a71779b068a57100305c0f09c1d1bcbd988c5eb1f6018d34a,
0xb5471419293bcaf000581c5ff1c4005455e1f8ecb50007849a5c5956716bb525b7f6000cc623307d,
0x556fa34c002bd1550ed45c555d019c5a1e77ab20a12184299bc1f2f680d37ac7d34a018fe4d1c9d9,
0x9e87042dd17fa00339e3a851b35d6b2fcc397571001655a1e77ab208619b35b2f34cea615430015b,
0x84dd2342d585cb3ace2e9244bc140030cbf976d5003186162c8ca3619f2064c6c2cc54861e81a217,
0x181b9ac71202d989ac1c000d8c1514c49b96da2e7048846654748d06fa45ab408c14006622d68454,
0x41c59296bf93016a7dc188f32c4d366097d61ce9c1400cbd1b7acd6862261a01cc170dacdc18262e,
0xaf6af575365432954d703a5370030d8e9eb7a1ee4dec2861261b1dfd26847fa0080e830ae24d2f26,
0xd633d1c41f2babc007ade87b937b0a18471071b02b892b3825d2a0c0993056a7c1aafc6a91408,
0x9742d1be4504416ae411002c2c247b6097d1bd9a1bc005dd721bd9ac2400575c21ed5654d703a6c2,
0xb0b095dd723a59a5c1316e05f89411001471ed7c5f5b86d59a45f090011cacdc18269f02c1aac41f,
0x802032dc13051d4cf13789ac1abe18c4a89cdc111c29f70519b61d26f8d007e4c9165d0642e826b9,
0xbc3030734564e2c8c6359e7050444b6e7123591c3c6227fa03930cf751d241c110010a77f49a11fe,
0x54d5917ec20006c0c6bb4dc001822e700b3c4abb0c41c00011674e499d760719366e2c044005aef1,
0x7a1b6899c18b9ba086beae41f8905902d297467f03258ccac251d365f1b36e130b1c005dd863a6c7,
0xccb05c5c006a4ef85709003134d98261d7d3a7050019d35ce499e751c0b2472b38241c4de18c4a89,
0x9fea3d359831a249aebe02c0c1265890c8f23c00c4a896dabe07e24c5c0c9634d001d175129d2c00,
0x1c2189d468d3c007bb09c2400d2e7f03258c155d4d950ca5535c0e9d3800861e8899c18b821c274b,
0x568e404400188cc9e50664cc183ac7bc6f0c0f09d2f0dace09d3c8f1b0318b6246634ea0c8f000d6,
0x6a4ef84613ace09764cb02405ac5c15c40064d9b8b08f0014fbb971045ea96dfd800337fddf23d76,
0x162bf1486a917030020eac42f91452afcb616129c0c00022bdb1e33d407bb1c00d4b531eec7001ee,
0x89303022c71aa0eac42f15a4914849ab46a000cb3012941e5d160a2afc521aa491a800c0ccb4a507,
0x9fc542ce5dac4c49fc008b703279d197656a8c204da7fb8350cf67f002335f1c2c24001b03133f2e,
0xb6adbc2633d486a001360e6dd892270e0d93120e0be48114444eb0900350709c554f03002eebc309,
0x1a80046f30c49c06e62e9fc007f6000cc7d7fe0477d1cace090246a86312a24756d9bdab4089ff03,
0x5f1b36e13007000bcc6abc86a000eac6067c832e8632cc4aa17a2116f47475ebacc0009fdea96c6a,
0x7f47d472b3824091a8623060e9e675300c4890b297537aec1c15312a25a12ce2e819baccac251d36,
0x305fdb0800c0199bf137000cb31224c5f061862e7dcb38b5991a800674d799c8f45171cc27f7aa5b,
0x846032ebe46df784c4996dfd341be30645ac00834000c4a891aa0eac4b37062d4df17c6f4fcbe5b,
0x7a0d0d15938c635c4a899e4acc5f1b3400034114461988b4b38bab1180d0002c26622d684b38bab1,
0x2b382409340d61b0798b62466283c15f72b1998b9c1bf1f234000575365432954d703a5f700218,
0xd15984ca6b30e24c15f734000c4a89c5f1b8c6be64db645306000ae2aabe2a8001941480d2977ec2,
0x42c1b2e07402349a8643662be12518418ca19c003430d47119765d7838d6d3c7d7f601756c22ab06,
0x8911ccbd26661938d70ba0f261d000340eac60678b2fca9f2c861937a0688467a75dbe83870aeab0,
0x463492dd93d062c8c73c3cb4a8e8740007419c670026ac28d0001e77ab20a1218428f23586c1e62d,
0x2243748ea451186622d30c60b56241b2c42866b02e4e19c00d15938c63548b3c2ecea002b33c504,
0x7000340112681c5ac6704400bb6d453c74001e10449a19dee3b1a95c4e71d314846fc75dbe83ab0,
0xd49534d875000674727f1f5fd96c67000d3bfd44c7a188c6359e4756665dcc467001e77aa189fcd3,
0x6f12a25b6af99981a131d4a15dd863ae25565c36fec31d40051d3661dc372164b49bf28400709c5,
0x510d0002318d4ac2840096dfd800331f4c1188cc8120e77e7932c61300c48ba244a65db00cf7989e,
0x1405875db7ae6b41480890d2200312a25b66f703b6aadb6c08c2633709c559104000e71d475002ff,
0x41e5d140586dc4aae6c714a457140083ac032cc006d2941e5d161b712ab9b1c5290d71001d94a507,
0x126adae408c8c5892350c0d5098807ae05a54ec3699bf0105a000e0534eb1f05a4d05a000cb30129,
0x7145ab1e4514849ab723d4150720e05356e3ac5a00153b0da66fc047200012a5d2f907198a592452,
0x1241e92675064b20a2bf1240041079cb8cf8905a8b4289d4a908abe16800664ac8ba0248aa35c42f,
0x6c2d24b000669bf4c12c001c36ce414b1ce48800d490451d36cd68f41000541c83814d5b8eb41000,
0x81a136e9c48b9d932e0ec482f1e72e89049ad1044b1755dceb1f1734d19a0440051d224b22f591ce,
0x56d557d89ad019d35c8f4501c19eb382409284d09fe5b7f6000cc7d7fe0477c75169ee6a4e23bcf1,
0x8c41c9e4a1a84ae42cce7560480433070009fd1278dfd1f41200012b9ee9baaec2bd436547478411,
0x3f4670001c5571816b391272007000c5302c305a001d925501a84ce756048043312400bf4d0bfefa,
0x6c03e260757e24269c79001ce72d031d400c4aa1700ce46cfd78dfd1f474001bcc827acbaa11c0ce,
0x14d5b8eb2bc00b798d51c791e4006b1afa449c26800a9323a440c97879d49a26c1f81d47900233,
0x7f60178c4e04c2bc222446e5d6dc7712dc02f64914aad26aa41e66103291c8f50540af380e354cd0,
0x329138147cd752601873adc359cd0000e061975690e0001503a0af54ce0380001d0270a209a787d,
0x7aa189567646c270a209634ce12dc0a7ae94147d7f601ba9b71dc4e04c2b892a49265d148bdab661,
0x805e31382b8907902ebd1d00007120bddd91fcbc8103619d558ff4c8c6359e73c6eb14901a5341e7,
0x4807f04800bf6ffa7120bdf4c8c6351fcbc81279cf1ba0d8bdc52406958b1d2a409c288269e1f5fd,
0x2684e5e812002e7ba074002eabb07e19c0078412342e7ba18dbaa55951e7124745985ac0b1819e04,
0x7ab203b2189fd1b19c7407120bdf441fcbc811bc5569c6d2318d4289e676cf1baa78ce1d87d7f505,
0x616369eb2e1c312a84fd700ce8111b0cdfd78c7e001eac827f614790015b67ee7070000495e589e7,
0xcdff77f12a26756d9bd18822afab9c6c582694f898e4d2d81c349982db204800b9c896365826800,
0xaf80c8901f1e400a166878dfd188580019d35c8f4501207079589e11fa7f43d1278dfd801eb35870,
0x9479001e37f6000cccc305ff839dfd2f0d9f5c18b821d347e002542f60e2fd3246dc18b9e308658,
0x4c12e2ac790013651d7c6cdb84c07e00079636e9bb2eebc07e46db98b9c18fac40a65602f1782667,
0x705ca8ba3646de37f433188c17fe0e9e615085a18b6d307e247500c9f6587dd8d1f9775c8e966970,
0x12c0b910d00007e46cf5b56171f80078dfd800cc77d063ccc18547e00312a25146d8991e4e272519,
0x9ada1150999825603190ba6ecbbaf01f8d046de37f600960cc77f4b9f5f7c1479002d585dc18bab1,
0x3a59a5c1316e05f8945f00147c415d6097c5f5b83a59a4c4d0003135432954d703a47e000796622d,
0x3602962901745fc801e342a9f2ddc1466d8349d207e459742e824d017d50ca5535c0e91e4005dd72,
0x34564d8a8d712a26796e737268f478d0a2dc0053e261e74564e2c8c635c4a899e4ae6e499a52c1,
0x661908b6571507900312451b62f60e2fd1b78e0026a588922795c86b149e1522dc350107c8bad09a,
0x869a370525268006619095c544823b8ac9a0010f449eb35870861e7589e116079b9d8d14e542dc9a,
0x2e71d18d14eeabb2559533abbaf0269142f60e2fc2e46ea278dfd80033811df338fd404d8c554a,
0x160f3d352509ccea88b70018d956542f60e2fc2e46ea278dfd802580ce0477c8633925b28fd3cc9e,
0x339d17f89e001208ae7d8fa3b2dd1b4a9b9c48b7001e37f6000cc6230604839dfa60211801f1c2d9,
0x706f66b09e660b74823b8ac790014ac60548ae17406d57460046de32dc004509e2dd4a1b22ba8501,
0x94817b565da882e27800481d91fe048ec3626800072f11e5858b2328db2064d62a01e12694fcea26,
0xc606c8605acb33976636405d57f201744331f6040d8ce84dd78389e46e9ab54170625205c0078cc6,
0x1745049c085a6f30cc61202687f2f2040da3ecf09e78cc17f4170011b4a9b9c489e001988b49a,
0xe000a8c6ac5e2489eb8c6cba01e754047f2da48afc2401c00bf45a8b32064c1705c006f339c085a,
0x1a9775c8af3a59a5c12e9059774c04849bf75ad7268007095054d703a46a000450e6dd364440e13a,
0x210004d89ec6e489d4242bc006097d3a59a21084001360e227278004ae412618c21179849d321000,
0x3ea0e08d011fc847fca701c001c8ba8124d9742304ebf9d42408c001fcb67febf26adab6caf57484,
0x250230003b0e93d08c00c4a89a85146d9b98b8990a86e704b3222098b5379527d636e7026b402007,
0x950ba2e40d2f42d405061fc8b22a481fadab6c23575825f5873a407002dd100d90fc23af03746917,
0x161e301d93a52fe01c0046cb501d983d62d9ada12ce2e264056e86012e0ea8e7dac64402c0989227,
0x5fd93ba87446ee9636542fe0e2f5146626b2649782c170001743d12c10d6861eb1c07d7f601c35e7,
0xbfe318d520660bc4533c2f423002cd556e709000bff4c08c0043d12c10d67ac7d7f70d8c1e339efe,
0x1f5fd2724578e850581aae407001d940495755fc8071277c626e50a0a80008c49512316602300023,
0xba874ba58d9565479c23d15938c6359e42abfd20bdc7f198bc7fe046b33c9a4bd0b4ce4f0fd175af,
0x917f34d20bdf4c8c6357647f2f2046ea76aa73c338283f505a14776bc9c05c007840705c2439d7f,
0x5e8ec05c0043d1235812001950496b1e407589e77ab203b21819c74ba58d8741743d12358070005a,
0x2a6916e5cce30dc005654d38c2a00147cd423c6b435f9c308c005edc35e57e1359a4cc230015e,
0x7f60104c4ec202b1dc5d05de11565597649636e72f452ab4230dd756916e5cd9a4cd2e1346b55817,
0x5c1c614070005a092fa482f7d32318d5d91fcbc811baa567ba733c0da406b028680278269e4507d,
0x456864d11d1d0e78dfd35d908916b31817001eaa10fc044000440759568675e77ab208619b46c12,
0x350a59243b0015e589ea3f1116ed9b47d65d14370022c8c817579627a8fc445bb64d1f595a008c00,
0x799e886107ca06c2c2bf0fc00c363a7ade67a218a1f28770b16795fa7df20a01acaebf4550705826,
0x218a2468a6c186865684c0b73ebd1240053dd40fe26b05b2abe18628689be81a6c6f0625610000,
0x824930615f959d402e29ac5c110000ced1c966b38269f06840b9c53629d40fc49ca0cfabd9e8083f,
0x7d613cfdc10fc000ec3f454407ade67a21847328cad9e8083b002cbb5a18a241f1a2d8a069da6cd1,
0x1c289a7685a7c258249957dd40a65602c3fb0626629c1466d8349d207e453406a17c29002e76458a,
0x4a18bf8a1664ae1c289465f59a29da7cd26f9b726425ae55f065d2924120003b0d90f448128623a,
0x77dfe802030a4120ed150fc408d012001eb799e88611cca32b67a020fc002873b4703b0003643d12,
0x3bbfa59ace098ea9f7a03f8602841c2b8928332c0bac43b001158d03f0ec0078ccc7f429000fc,
0xb9301b957db999a6fc4d468360001a05ab905800049853c85a0480004b4a1cb0d0ec3643e3ac0012,
0x5800841f87383f002e3b9301b957db999a6fc4d4683b00218a271b096090300b96ab84d81fb8d47,
0x6e9ac4150b9026c1dc5d2f9af1f6b291416a76850d82b09e24825470edb00fda263d414e0430e65a,
0x7fa0080c1207024d287239efeaa57f4e6ea1d319ba6de9e6df628368d01601c007a1dca1c36001fb,
0x9c0f00001008037c1f3bd00f01c230dc1105e318d5686610e47e1966db95ac652ef3c0a4fc77dfc,
0x2edb93f33c77dfc8034a03de450aaa6e8a1882a90a0120000f285997e40f002abaa5fb0a1baa7eac,
0x9b8630ec0005b447651b501232f836002abaa428aaa8577816000230dc1105e318d5984391f86429,
0x42c407f1d516800058492b8160011b450bf838bd14c008c4a16660c1240077de049840001de791fd,
0xaa428aa863139fd03c0076436284ae42e227f1d50d80048d4075c36000167645a0d92005800284ae,
0x2a90a2aaa15de7ee346d27918c4e7f416001627865414d938c6359e4160d80f6e712885ba7e599,
0x8e05f8789328321194006e9b28ba0909c5f000057e5ba6ca2e8260b09c99a0c5a002319e4492b836,
0x2409f90c5a000160d99346c5a7721e6d32f791fd800cd781010580019405169b4cbc5a001946662d,
0x198006d1940145a001d9195d741c160000f79e189aa55059d9195074045a03c00755d17f065001d7,
0x588c3839e195c16100661a05a8d00f001e40edfd770cd48068002aacbc188005a10040000c728dfd,
0x77e79d2d063060e2fc2e826ac6c8c07c621869996d8c4afac006c0f0000fd15986421d8b6318911b,
0x63139fd048005ad650702439d7fba874ba552049956340f7a962785e30a5fd8025495433189ff,
0xd18630028d64d0e655db9b86200231285997e440002386c8977c5998b66b0a2680491224d969b424,
0x3122464191551f60780096c18642561a80004a680a06219990645545d1a51a000892561986600347,
0xcc1e18edeb6adf6422489edbb84c483add3702f364da118359218a0f2bc1ac0076e6e08abe07a0e,
0xa19960a06b87e8d189b164d0e461db2a6be089fd96edeb6adf636dbb86dd370d936b0f1a0001a9fd,
0x1b8001005a1a2381a00054963b9edeb68deb7edbb86dd370dd364da36d4c1b0000920a6662d1a112,
0xa4e86789960a26d9ba1fa36cc6ad182a6be089fd0601498070001b225df18726d6586f0020c47194,
0xa0620006e1c9946662d44877a1828a3593439db1c2781c0001bddc1dc00be60a6c8720022d1be0a,
0x800cd781017885c9747000070049e47f6009a0c7335e0405e21899912a0a975dc1703b1c0008b462,
0x1f400696b688479001dc0ec3b0019912a0a975dc1703b1dc007a9dd82c681c231124361784a791fd,
0x788c2b00778c41baf9b77c5961f9db9aa6e1f5e71dc004469664c7e0026d99e6a032581e557a5d8d,
0x5528bb7adab7c28b6ee19ac66b74dc364dace07f0007e76de79a87d001e47f60031ccd891e040507,
0x6ea2e09e09212e77d884002deb6adf636dbb86dd370d93689b890423103183a019682d0ae4d21000,
0x9c4340971d95613054cb9108a002679a825220008b47f64d0e76d951f66d99e6a9bab62671282879,
0x72a13334cb7f64429e6012015aa05a001db221955528bb7adab7d8db6ee1b74dc364daa98420a25e,
0x1205c97484000121dc4016a38211991784a2b2248ba0a7c5b28260b2648a446193f19376a97a671d,
0x6a60a7c45f22c006645e128ac8ba0a7c472825b444884221db770fc76b1d84ccb910a52826022800,
0xb84337f6dd37018364da959480600022de722c001f87d22c7d001b4651f12540044b2d64e8d0a2aa,
0x168491b88a8b4954487d2a1968ba0a7c4728245f860259ac8b444fca75935528db7adab7de5812db,
0x36b0e7683442a5e3c5f482d261c8ba805960781e00063b7adab7d90b6ee1b74dc364da8a85a00070,
0x6ea38465e47f5b730a0eaf8211c0001246e2548a44b2d64d54b7adab7d8a63590892dbb86dd370d9,
0x76c1e04870078001799889154640790022d8c47f255936551b99e6a9b66e79c9925a09828888b879,
0xc5fd7906e1be860600076c7d1b9121c86f65a861ac281ac00049e47f66e31e24655905507d0005a,
0x1ac63b7adab7d9089227b6ee1b74dc364da118351058ac8b0e519da9e3110118c4908d4348e9ac28,
0x17a2d1ec1e07800b9d545697439c68002243110b048669a02807800060798b6312541e7a9dd82c68,
0x1d90592390dd21bc000f2bdc727876d461ee461ac00061d9194168390774a430f2bdc431c51e78,
0x455232f06a0022d8c4620a095642279ae201aa008d10f11896781ef92dda91d25519b29ba0a65862,
0xc4404631242350d65c6a2563443de2791fd8005c0c4c695a63276e41ec008d63907e0e73ab8b405d,
0x68000487b1ec0047f348650e9e18a51a4691cf71f4006422489c460d64b629da91ebc51a789b9ab,
0x1a8958d10f455e22147b1b87265a6ec6c2052dfd806600adfe782656c9ba8ba862202806a4dafc26,
0x629da91c34af5005188c9e3110118c4908d4348e06a319ae6d254317f63443de46586e1c81a00197,
0x9b4c00ba09ce3248906e0c5fd79026001dd82c410786b1bc1a76d8dc3c1e0007d6422489c460d64b,
0x1046a2563507eb82f1201205c950850023443de2172541a8008c4958d10f455e2be25479c5c2fa0e,
0x2563443de478a5822c009e5951aa8ba54288fea9779a88288b0022489c467331cc3834979f482e6e,
0x1ab07472f87ba6c6e9e76ae21258002546e8d10f455e2950be3020e23000048856409bbd60b7d08b,
0x2f0b84810b3c4880009bce2f5824882689c7ee406e888001ed7ba9227000aa6aa0a09a0023443d15,
0x89c85c6c1f11827825cc1071cae09f002799b31c22224c3b1b0c41f805da0d09a42a5e7d20b106b8,
0x27ca0ce2f52709a2200089085c6c318049a0adfe7b9e03f4a0001fb8fdba8324065920ca8bcce224,
0xc41f52e0111a570adfe7331cc3834979f482c41ae0967ee346e8b842c88001e2780fd2580025888,
0x258007ee346ea8e71e0c9009a50a18659b16e609a282522c0076d8d0988b2323522190892272171b,
0x30a0e9565482a903002e825a8ab1b1258002323522c967b60aa41a822c0026aab881e57f9ba7810b,
0x8a91186cfccdb38cf94622c12259fb8d1b48d68e9e5ba659f922000791fd0cccd8112048de5789dc,
0x852123249c00111cd98acfabd5184182df422e296deb264e971205c9509a001e478a5822c002205a,
0xa2825220000489a2680076d8d2731c9e277c9f3827000af6bc10609ce2f59dc3051dad6a91744d8f,
0x221d9194161be0e481230f09c444fccd98acfabd5184182432811e52690b184c08ba35951931228c,
0xcd98a76b3eaf5462404182432811e527e50665968c47e06000284613022e64e541228ca282527c00,
0x368db5301e00068b7adab7edbb86e2b74dc364da07888061d9194168390141dd290c3c2705a444fc,
0xf1b01e06155b9edeb6adfb6ee1b74dc364dac7c180015b5b2e7b7ada37adfb6ee1b74dc374d9,
0x17254220002c1bed0a059ad992200001d585a6e71d2deb6adfbaadbb84deb74dc374d9368db53068,
0x3f3366b9da222733a88f56888002deb6adf62adbb86dd370d936b3ec383c51b38ac0880608fa5c48,
0xaf65421de2b1887001dd82c9fb7adab7edbb86dd370d93686b1046b00063d1f4847c9f0005a4461b,
0x444fccd8880490b284c4184c08922e64ec096673b7ada16c18b7d8ab6d9bb86dd370d936b3e0f146,
0x1205c9505c0004964c951b9129c08a8ba2d9ac7e09e0965872220007646505a0e4050774a431ac5a,
0x370d936a2a52088048771019325638017008b47f2ce3666c050001866e36b19c064699015ba01400,
0x1520a7c656091b20c5fd1b9e4014001691186cfc0167364c49100121dc05002deb6adf62adbb86dd,
0xb86dd370d936b0f0900021c057749f82edeb6adfb6ee1b74dc364da1f5908905e8b63168095061a1,
0x70680d76763255d9b79e1846f251e4001e4701c0007a824b9d57545783887f002deb6adf636db,
0x100872563821c00061f6676ef55e6779c88bae0aa219628000bb6ee22000c022d684b38b9f16e887,
0xb005bcbd9355d5479e186759bcb85b000a021c791246e22a2d684b38b9f16e879000121e4771e400,
0x3105b0005e128842100006c218bac01b4c7806530aca3002679a99d79d5a5517839ca00010b284c4,
0x1e400b9ee91e5d9194168390141c5b048a06559655d54815e78619d6df2e66d1ba5484af81b28ec0,
0x27000681908b62417884001e41ddfd6422431c77000181c0871dc70001d9194168390774a430f09c,
0x28e27198460a1cc9cb1c10b0e978341980026ef5824278b8611324428c0017999891f1522f517e71,
0x4488a8b58a170a3c3a670d19d978187d20b684720140004870676671707710087256828e0842722d,
0xbd9ba4705b0021cbe45c67a6716c00015db1fc5bb7adab7d8db6ee1b74dc364da1e466124951bb2f,
0x99f2e1a99566c95a54660008c8b23516c186759b99f2f6545ca561ca7a9cca82868148c6c5b0005b,
0xb6ee1b74dc364da1e42616c122149bbd60b108660606a9e4958d10f22c260006a172f68686a0019d,
0x8619dbaf2e66d1bc945b7646541d2065b07815b48d5baa550b048260020aa219616c00b7adab7d8d,
0x1a98f44d216cdd08bc6600214848c91a8009cc8f3a95a1980076c7f09ae7ba4a0656ef55d54221e7,
0x5183c172bd26ab71060b42c42184c08ba359525a64c7e06de2a5e29c58206dc1851eb5701ad4f9bf,
0x8819eca06a001d9194161be0e41d201ac5a4461b3f3366b866b7adab7d8ab6ee1b74dc364da8ab3e,
0xcda2acf9485186a048967ee34a39b4172791a8002322c8d59b0606e8706a1a800bd9ba4706e002f9,
0x82d9089c411181a92e47518621befb43d9667a6706800830721bc000487b9a062188001691186cfc,
0x986606ae727c63d1cfc47e7323d5a39dbb5e005002deb6adfb6ee1b8add370d93686a7a9dd1ac7d,
0x8d290770620010f8693971c6600026bda34a41dc188007c62067b28098007c60c1b9c18b81a00005,
0x86cfccd91f19862b9e7323c26569c46ed7818800b7adab7edbb86dd370d936b3e8a9481899b8b095,
0x4908d4410d1986a06afb43d9667a670d400138579a06a001fd800cc0c4c59589d612e41980016911,
0x7749f1ae0bb7adab7edbb86e2b74dc364da1f4416422489c4692c3576a476290051abdcfb350118c,
0x65435002deb6adf636dbb86f8952dd3702e838d93689b89c2d11a4819800bed0f6599e99c6200062,
0x2205b0003576c62829f106af643d158d1ee6bde2791de7f60b0cdb283466b9ee95e2eb79c889aaef,
0xb86dd370d93689b16c00892560c46e001996862d19800128548b454002e7ba57879e6a6545bbbeeb,
0x7fde06c9056f9b71b85b1bc59405dc9e334a81900d400afeb92d0229a06f001db16edeb6adf636db,
0x6ddd2ab43c90e450b47000336cd1dd6406a7f46e16c000d48715066829f1069ed791de7f60082c33,
0x2f61dd196f9b71c2ad9503c73de292ace10479001c16ea2e1dc00122541c1192a1c18b872001be,
0x91d904398a1eef61dd196f9b774aad0f1cf92a43914410bdfdb39e416c007d5e47f4337fe087507b,
0xbdfd1a8429783492a4b26e27118240007d80a07746030cdd48207e002f61dd1c1f40016f3e51a46,
0xd000892561b9fd8042b7f9e47461794c300c000b7adab7edbb86dd370d93685b0f1db6342490e45,
0x3f881228008a1fa760850017855d513886e001936567916c0027c63d1d1f864fc9cc8f7115a5e1bb,
0x408643b4fe22800204804590c3b48c00102421cd2995c580647a63c190003c08a290c85708a0011d,
0x975e10414e930ca74666405d4084003e5ec3e20fb451664881000812012d2000049c64190002288c,
0x14cdf13e5d4ec4711c000cc317fdd4405d1930550654e5b6b914cdf13e5d4ec47230000841daf81f,
0x216c5c6825761e821000218b88c80447981e153a6632821001d4405d17fa4c0ac550654e5b6b9,
0x7fa4c0ac1d8b86d156095388190e451d84f0001d0425d074005bc21084007f6000cdff745d440447,
0x639884b41900064290c8570640004f22adab72e0b76e113c007fe600ca09785b153a6632881001fc,
0x75101745fc7fa4c0ade50762e700550654eae4ca06ec9b00769140a9904f0848049c640e90229251,
0x6772e66d1bc9514064483bd7614e5d0c5fd805e40adfe812177443294c19000477906a13a17a5481,
0x5519dcb99b46f07c941b000541987e1eef61dd196f9b774aad73c240c03476c7f1b9e78626a65554,
0x1eef643d156f9b7ab5cf06edeb6adf636dbb86f8b74dc364da1c072952671441b0006e79e189a995,
0x751e28a4210005a642277746b11a4b91d461887e1ec6a7f6f60cd15921d20be430740076c7f1887e,
0x10821910240bc7b22efb67a29b6342751ff0b274084001f91cbec2f0004c15a2e090000b8327fe54,
0xce0f70927c1e42107400bdafb1f87b0b000105b1af43c92c4697c91525b0248044e18f090008260b,
0x43c1db9c6e27c63044fc47d4e6ec05002deb6adfb6ee1b74dc364da0773447e1943b3e6294691a47,
0x7d1242606c000582cb25e41f912679dca041900001008037c1f3bd0071a06c0141e0d41906c2c,
0x3891f4398366eea1d0185aee90a4bb628fccf1df8001906d3912440790110001b7908709a34bd81b,
0x19819002f61de3843d19791fd800666f9b70cdff7820a405de1646f05c0008c3705c118c6355a198,
0x779dc82d259ba670899d67abe2a96b83420892ab2fc5809428ac68302c19000191f41705c007c61a,
0x2fb199a98d062789dc9558379c1b002f61de38465e4789ee7f6006de54955e079d625a18377d95,
0xbec66bbef04559cbc4170018d06df106a0abd877065f94661d791de771fd6dd6866195afa6e08819,
0x69d53011c306c00b8ee4c06e561ee63841a002799d4950a22d4bd990640005c19b9ee9baaec82888,
0xac09ae2b11b64d1da61d444392d103ec8e20d1e06c00b801a06d500a8e854d733981a001862619a,
0x759a079334b8ad355670680038ce85841e0016a5917e3981d001360e49e892270c41f8060e910b8,
0x8620abb48866da965a84786ef46e6a954d7450190493549aa5652318d43612db9a922306adab6c1b,
0x75e78619a06ce869967011b846a102b4ee43420001334b8ad3556706c00b9ee91baeabb1ea79f20,
0x425d62b64206c00209cb90824000310ae0108c00688040856a590e5084003a1bf59e163942100183,
0x1342442425001b82ac850840079e557855e1820e1da4d0841b6696a590e608e2451c0c6e25e09103,
0x81ac7727ba468f9023f6e71209c1b589e1b9301b9654b985338580084258925752c1b0000c9625e,
0x1ea5896860eab785e37f4a9ba9ac77074952580c624a3c860320bab40b14acf6bcbe90c200011b,
0x2e5e0840451d890c41f806b82e025001b870e420907542503b3c946d4beab64314821002e306c1b,
0x14829001a2011b00fe10b3dad3b9b792d1ead44509400094214b804688210022495d4b098000303e,
0x9781301a60050210949866a2f72c296c00451d890c41f806b82e0040007542503b3c946dcbeab643,
0xc62f97147741214fdad1124b04c0058983aade1ba9ac770749528fa46408fc27824260303e02e58,
0x1124b01800a96916b0250000c04e5e968060882508400a928f6b0140003e0f40c2625e9699a01833,
0x14c14094068901f08e0e93476010000f83d02c0c0865e968060cc31971476c1c390824741034fdad,
0x18002562c8c6350da7966dba049148310b6a42006edd3640479e18955e2786408fd5e19c7409e09
]

private def ch_3_2 : List Nat := [
0x522d0a218c49e77022e5a1b9050006660a0edf92b1b28ba091b56278455956549102e0500045707,
0x785e37f4e2952580cdff60ddc8e1b23020b83a442f8a528a1395d998b40c17e890500046f2f04a75,
0x21aadac05d6da13c4819050000685cb7adab7e67b6c04050040019b23f205a01b00006051ea58968,
0x5a1e1154e29565460db2826440b81f001ea58968785e37f60038995960cd31e249d489404b21b9e0,
0x971476c020a8cfa838c2084138f5a272dd0840ff3b813001226ceb444db5084006ab332602000162,
0x7810108000102386ea2e07de71b609955b27860a579998b4530a2759a1959f83e0300b97a5a0ccc7,
0x7f1279f201b609955b2786ed57aec1d2e9b7adab6edd36413890233120e9347604c00791fd800cd,
0xbb1e78620a221998b6ef0a195a7a75048210000404c951244008013001120481446c208e1ba8b9c0,
0xc02e5e9683331e5c51dbf45e37739cb742b43fdb53b97b02c004484925424002e7ba41a1baea,
0x6ea2e7001f1b609c49e7c81b29560a075e16662d6695e0a0539d6686567e02e2408cc483a4d1d80b,
0x336aba782804c0046dc0c4828a78129e6956540c00021b798d210044501309012080141011b25638,
0x301a0118d0100043d20a70958d5ba04d1b032400829e0a218c49e76e568030007a9625a1e37f4e2,
0x60de703000bddfb069a9659e263667955dc79d8302c0002c0435da05a23fa71e77881a9558d01000,
0x60e21785b624e096f6559502eab6441322e7011b219e396013001ea79e18cbc1904813001e277255,
0x2123163514254138721e0482079e38589683899560c199ac9925e0b010006a59699c0c8e01358968,
0x79e1802d99019948d6791841242c0b0022d8c42865275cbc1202c0005c0f0719d06c047c40b08599,
0x1f13305c00b6adb0e0140001d6681e4b9454ccf604c008d5ba42c129e6956540f0019699c9060dea,
0x12c558b8090006d0cac893c0982c0e024000ce4f050175402a3a1535cce60500061975399535599a,
0x78684bbef04a5953287199e75bcc080a22dbcaad1285e6f4699825d140c0ab813051fd985e402649,
0xc821846c0f6d006cbc120245c95675784288b55e1787a32abb4a4697964d02400636e7ba6ec19c88,
0x906be678159e038007a91b1e8cad1129199e5816531dc0b0019d06d143bc0b815b76bd837a9e7,
0xbc19539c8803983bb07479e18ba4788919002c00024185ad65654e70398302c5b64d40048a142c09,
0x8740b001d90586583907405d290c0902cd75a2ef2200f1d2e96361d02400baaec03c00062f15ad65,
0x9525760c5443d1574812319e37f40b0011bcbcc38382d914906bc621ec1200168bbc8803c74ba58d,
0xba47e1ed8d1de5595119749af916430b4120000b35ef15aef02200f1d2e9635908921d589e138a55,
0x9d4ca15dfd800337fe04d2de505800138aa7f42205000916431d813001625a1e1389834beea1d066,
0x6540600255be00c7844885d5e9d4ca15dfd800337fe04d2de505c005ad6504d959a8089540c14617,
0x70db33252b848ee05000018661ec77465d26ddbe3bead73c140599d05d8dba57603c1322008bbe6a,
0x8125c51dd47950193dd10364cb38108bb100517b70db34c52e6fc825a9283240d0031a6896a5903f,
0x7fe4c751d1404060019d9d595bbe952200fba6de636557855e14c133287a825af02a5a978330c5ff,
0x1985415de41386a1ec774643085dd26ddbeab5cf0356b5945304d951822e02a6a9d4089565a05433,
0x300c000662b87e02c0079e769547378ac90280043d122b8080000b450127a9e78611bcbc0643c47,
0xba58d6280802962784e29565460c0b455d20304e7f6000cdff745d4039409142d004001f87d18a26,
0x58c74ba80100001008037c1f3bd0071a005044040241c0b00606ef15ad65bc19516d938c48803c74,
0x1c0500552
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1145 69 0x8000000000b6ff000000000005fe0000000000003c0000000000000000000000000000000022a02000000220c00080202220000000000020220280222a020c8c4a00a41cae4041000040041001000040040040040000088899880009888010110818008880800800098188989009181260500372c4f200000000000000000000000000000000000000000000400000000000c00000000040400000400000000023002109130610000000000000000000000000000000000040000000040000008000040000000000040000000000040010590008408011800410000880b8aaebae000000005014d210400401998c800000005552e000000010010c20000000001000100101161850605014055408884100000116e6666662000000000055454415d04184147007657757770010604514767766fb7800004410000011451c31851471925dddffddddd11111191a2100980502be38a9062a820008efefeeffcffe00000000000000000000000000000040000000000000000000000000000000000000000000000004004000000000000000001021851154000061c71479fc25644404467f6666666064424400002556400004cc604405041d655d0112654205118e5666464256564406e744450646464002d64248039b9b999fff7e7f9f85f1ff57
      ((Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x37666001816ddbd4ddb553d49476650011347257966640011948a569665798c004551e95a5995e62,
0x15e56d8399c004ddaf6c9b54e5493acee4753857d9c52e04074e18fd6f8042a6342860d8a56c59,
0x97169975e397873526329ac0052d454766a0026651980998006bdb55251d86d4b9a4001245961268,
0x90d6902da84682f289e99b4006b1489ae3d90c1d6a077390f955a6c001214752c3012c002575665b,
0x779485b66b8f643075a81cc7778ce45a4c4468f42a66b001384e5b07dc5e392075362e0200a565e3,
0x4a5302f4bd002655826735cd93755f5719c6f8829a2699992c53db16d94907e6a3856f68a6c9b580,
0xa0d04a650108b7105028f0077f8360dcfe408000e43840902002542f6554a400328d033ce934000,
0x409387dc088ba3c534e4341290dd3f1c0f73ec81204003a5355fd9e4fd3f0018e745488e14d391db,
0x671669a16c611be4b2690c5876354f6c5b65b54907e6a34d6f5d9a278cf40bda81cca98fd1a1422c,
0x290aa6359c5a16d35cd35a96f5d9a278cf40bca98fc2876d4d1ca2e408005826735cd93756a57d5c,
0x53d4b5a1866258c888e15b4185bda209a3e53424050db719d723529000e73a2255996c611894b031,
0x616f688b1098e48f94d5fc0064d9659929001919ac81409294dd465e902001af6d66952668474dd,
0x5a14f6d96d35e6a34d6a5bda278cb13914d1ca2e5fc006bdb59a5499a11d3754f52d686258c888e1,
0x97a6b0025193a5293d7f5fc005c8dd5a16e61a25001024a57f4dce73a1665b1846252c0c4a42a98d,
0x90e6c1ccb378d025a468468810008189481002658957f5fc0095a58960009665b4b25c53db197549,
0x30145209413f18e4dd020017f58267364dd57d5c672686fa692092c53db16d81f52ce15bda220666,
0x5e99b55e6c0017f5194a6d66600004609374e5b25fc00582673715f5719c6f8576c5b553d214752c,
0x8adc0028a0000849b9912c4256c6075266e0014469938201f79b80038a6c4e5b29a8e13f0c59b400,
0x179b139149120576714d81e2f6fc0b6a1aa1cc0c0bd846287a78c9e5a51a738652808e7a4dc1508a,
0x2cda23856f81c009b6689a66a3856f688a05e993529446c5912114f2c425829ce001396c26e4b14f,
0x5c1f75912c53d4b6da0a002666d1bb73a074e5b29a8e15bda22cce23f0c57380001157529b566e6a,
0x1cde39b8005c97566e0a4ddb26d5395254a1205768d1d6fd385c16a53df778e2f0266d000e23f138,
0x4754f9c0007dde35912c53db1120576fe2f0266f001af6c9b54e5495285768d1d5a94f52e2f3856f,
0x6c5ce0026b961ce281939b166280009b9379c0e15bda29bce0388a0280004e16a9be6f0026a515b6,
0x3f0e15da71002685b184626690c4aa635689c0dc5b4d7384a4670c515db13d14f2a5219bc0052950,
0x9b800281ce5ea6e999b44e53c6c0a00026f695384edf4592716d66e9614996e5e9725d9b8004de70,
0x4754f52cf9178b1644098bca936cf4534518fa72002716bdb54e9494754b384fc31671001394f1b0,
0x49df1002500dc422dc36104fe9d40051c728ca740014f17a2f2a4db3d14d1463e9cc006bdb54e949,
0x9625b9725d280009464e94a4f9d0db2a45a6702d71846132328e008145c57c4d09d6544c12b2fe55,
0x5b184624310bd87635a85a16d34d6f315e34b5349c9379c0e53e4b1644099cd1d981496c65f139f1,
0x9d9820126e9d8005c9a55f2719d800281139925628000282637397a9b9a369d824e16a4edf459271,
0x25916fcb1041ee235031b18d2ad6d3cca0002666edb481d396ca703856f688b3388fc31607001ce,
0x2827698e079b5725d59b829376bdb26d5395254a15da3475385c1a253d4b7de018bce1591285a5e3,
0x7dd4f1a5912012c81c00388fc316760011399256990005c97582a6d001b26d53915d9c3b95f81c00,
0x9b4006019f529b157d9c53c696452c5112c002074de709b4e15bda29d8b33adac3b938529b157d9c,
0x6140062d6e9b586615684b00098d025826481d2c5c9759b58b529b59c1463f1020016e5798d62831,
0x6b26e61400581a995a579665b46e5c9755d61d8c978b659d5b2f8f381c005c92c9ba71381374e9af,
0x99e6f35e719bc006a560601ac9ba600025996e5f0025c9765d0025e97d496c66053e070018581d80,
0xc5876355b5756d7ccd35bcc578d2d9c8f41ce702a59c8bcf90b44e2c5c69bc004dd3a6be7700160,
0x95e609bd900c5845b18b63e672800061d90575900026e9be77394e0572714ed385a9665b184625f4,
0x6fa2b9a4316340a9c16d798e15bd761c9a23d0e40bca98e92117985000a0409ce6166481e5d97e58,
0x2a59c8bc2d53d1d5245a6d6389c017391c62c66f0016099cd73718e3756a5715f671485396c9a184,
0x5194c6be71001665b1846243161d8d56d905756d36548538d734d5c8ad6a5bd76689e33d12d1cc72,
0x1b3814269bc00605964a5724a400615724b0e89c585002649765f961859bce89c59063c3161400,
0x3f87c1f8f51f8002187f3ec7f000e93787f4c000952552fcca33ce9378d125d204ac004c12b2fcbf,
0xb54f392267151d16a381f92b218ca33ce9378d125d201f8002fd2721800940372dc364c0cf1fcd5,
0x29200260268e8970014853a2b1c80836dd51f91a4852d53c506c4a46723807c7e000a99c99c8be70,
0x2c673475496c6747c4db05c8d2a45a6722c0b4d021a500de752dc36714084fe3c1c0343d47e00268,
0x5b16a6118997e589464e0c5876356895e5293d6d34d6f5d9a278c2f6a0739bc7e25d2d9ca703e626,
0xb4f953dc02c51d021c65263205c1c8009809a3e020004a66e9dce86dce5381725993b4e2647d25d,
0x4913e00260005996c5a9846243161d8d5a15d5b4d35bd76689e33d02f1cc974b6722a59c9c22f,
0xbe6f6a0972fd535491d020003d0bf52cf91dc5e9ce3e468502fc004851d2a5496d6479c0773e4bf,
0x54cc2484ca0011146e569665725c009755c97e5895c089814e261846243161d8d56d5d5b4d35bda2,
0x25c5957d606299c6b15e538ca3412153d4b6c4e13e56f6885e6c23a07408000a91a0f47296d34000,
0x4854f6c5b607d4b8f4e10756f68a3a2cc5e3e4ca0026e9dce8394e04ed387d008991722c06081600,
0x53db107e3d0763a178263907278c4512e00344009909757d60671809c548538ca3a0b01ad8a578d0,
0xc5e9029be70065354009a15f582676726935e703856f688d14851d300a91a0d03d0b05b5de34400,
0x2080a7b1e9014060c615745ea3788633ccc3b0e31c005000390cc42368de001de5b4db3d07257587,
0x92c72065e98e03161c17014003555b60d86631c90a5a85b55d05cdb8e072065e38fe455a46572dc0,
0x611890c58756d5d2fc4b00121474a91a1496c5b59c0e15bca2688052c0b3701c6728f90296d19cdb,
0x330863b0701c0002f5272f40033ccc38c86000b02cdc0380f9208b14b5c6728a20416d7ac4512c98,
0x7a4060c6157a9d101c0c92006001be7006519400178778ea48195c02080a7b1e90c5ea744de2f4cf,
0x61c05001866316d140db028002a468289913555b6198c7256d5741036deb1c96972c7019482029ec,
0x6840554d52474050000553db16d94907d4b8f6383841d6a16f6884b0191a5a5e31c80a59cdb18450,
0x5f8a91a15636d6d619ca56cb077806000a081c7e9740897e589458595d9d9815c9c548538e88acd1,
0x300045d1f95e59028006755c018dd56e67619a15f96d2a55636c060000657cc26f91f20806001a1,
0x380b312c006e8064e8e839cb02cd5c700e0208c4390676a0779065732e5b78e5c5a44b001b387826,
0x558e42c467645c60248b7ddeb148060000a5d4c14851d309496d6703856f6880c12d573157e4e8e2,
0x4b95a5845e5996d753065c4851d309496d5a99c157385ba9056f5a5a2019e30313a3a0e7570b0,
0x96c60525b16d65c9054f9c121878e14e96f5a5a239de32cd5c2c0f92c467645c60248b7ddeb1484b,
0x6d6703861e5bda24e8b339ce03e55c2c0676a1c01dc82906574d25b78e5c5a470002569611748e59,
0x6ddba4e9b65254f474700004b028602194f4847012c006c5b65253a4a8e72095c2c1c02180047549,
0x6d8d39c14f5bda2030860011702a56028001c04b374e856d864e9af6d96d9c14f34c0c6896f12c00,
0x96e5c5a5e32f54c3e4b119d917180922df77ac52024006a5ac580bd000dd3a15b99d865f96d531af,
0x19cf95317e6b160024002c4676a1c6728775b64195d5996e32971475a48b36dee234670025696241,
0x2c4f919c005f9805804b0022512d296755c218602c1c02092a525b16d54f9c1213861e5bda22cc09,
0x4f1a26cd6f3866a52db5475492fc00574b661c86001506c5b65254c4752a52d44644e13f16f688b3,
0x53db64e94b3f0bf0004b2fccb53db64e94b3f0bf0011d525b59c0e13f16f6893a030cb000866b0b3,
0x180919cbf32d72011822cd3c689b35bd3a385b89a8090019b32d4f6d93a52cfc32c002fd724b0cb,
0xc1309211c0005c8704a40455c6719c001c0bf6095719c70000b34f1a26cd6f4e8e16e26a2fc00,
0x9d8cc0014c4e84b4b18802805330009a94b6d51d524cb001af6da7053ce1031a25bcbf0006732c67,
0x5794c57d4e2c19c340f94854f179b16c23a07408000a081c050219d32808002640280502800330e8,
0x40d4d8e06114187024002c45e72a4a5b4f41845061c09000cc029722cc08024971c1601ad8a6b0ee,
0x6b0ee5794857cb0670093095646921390b1179ca9296d36c6114187024003411a4854f6c41f024e4,
0x805f64e0534f8614a1697ac10045da024003095676c610026b9625193a5794a4f2045e000b31ad8a,
0x226298d025805e990095ca6d37408000093a0dd5798a0c42f6356d2b0ab6b0ee3ad466c9b557e69,
0x17a654a6645c975829376c9b5375395256e6351d1b14f3ae224e026804218f94d090e4728b102400,
0x5e17d985925c57b655972fccb3856f688080240a014672807e81c050007025c05018050026298ca0,
0x9dcfc3a0e217db16d9704e13b5254b7de0f58c09000069b929011ce020006d1829c4060000100803,
0x5c0e13a8eb4f5452b5ff4503c1840017cb56d93a38970688b12c903178005b56e3cc0a000085c99b,
0x8dcee3ad3391ca1788370d90719c005c99b0298d0c0b46fc5e3a13a6bdb36d93c0554f095a27916f,
0x9464e5bc2394a4f34e207ee0f94d6d634ba940310c0b46119c2e0b76fcea0580e7903c1ddff0a8ad,
0x19d3a6cdb64f425688e15bc7e0005f6d93a389b42bda22c870000e86e93a6cdb65253c53c2568914,
0x3a823171b18bceb35d49452101dda87909e21c1146df821097001b36da05095a208c810019b1c0e8,
0x4e93d031a23856f030001808125cb36d1825309e001a25bcd33856d6198d52c310c0b42d98462a20,
0x2dcb943c67000080311747e569464e2f25293e532ea502ecb82dcb943c0c0009e1f8c1349296dc67,
0x95a779b8e26b134569aa7b46e1f8003a0dd9de715798f1f80045d1f95a5193a5293e532ea502ecb8,
0x19e562f0670007e5bd637dc9e12e71738e81f8009dd383889e000d35b58d0c4b4628ea1f9ce12e60,
0x2c5a25bcd35b561619d656cbf000e43b53d2d1876355d5b5d134c436a9638083b0e9092800045d1f,
0x58cd35b561635c70c58420898470980004b7395154d5239d1c452519395694a4f94cba940b82dca0,
0x2e0b70e90932c006cc81098ca0016d5858671d5b209d6308009de7112cbf000bf9b8e03953b4e1f4,
0x2dc84281406f9c00b58413c49840cb00149515b5330009464e1c87394a4f36e4894c716a8ba9403b,
0x7095f495a11c83061de3039b1094178f8650013d52e02331149464e32e5293de394c452ea50380b8,
0x7d163384cc83d4f52db61940012dce39d4853a2b56513570c234d6f58da27dcb1328cb391406f865,
0x3e4e4558c20006b57d8a670300b98d8fc282600034cea5b58d2d07e000671f8bf260659b8e04e13b,
0x809fe452519389894a4f94cba940b82dccb6a02f0b98a68429635572d4b440ccf0003b0e90932c00,
0x93a5293e532ea500ecb82dc3a424c10002f0a58a0a4002d0b63b503310d00004b530e53093d3314b,
0x634296a0c13e53d3314b809149464e94a4f94cba9403b2e0b70e9090e800310c13913d3320245251,
0x1fa5293d6394e022ea502e0b732da80a58d2d0b540c3b00060204972c4b31f96f58ccf4e8e0394d0,
0x791116843c4cdff8b42a030004e94c12c97000e83885f348af6c5b6688fc524b12c93d52d149464e,
0xe800030650e83b25db36d881329a253c5f5bcdd34ce11f96d6198d4f4cc56c310c184629140595e,
0x2ea502ecb82dcb943c0a0013a179b36d8ca688dd894154f16f5c26d790e11f8eb446560f13d2b5ff,
0x622676418f0c43a001725d43b1840a634302d1bf0e92c531b617cdd8966d4451b95a5193a5293e53,
0x2dca0184000e8e8389ce0ed384edf458ce13320f53d4b6d85e0018862e676418f0c43b002719dd8b,
0x78df72c4ca4e08f6394e8ac61194e4501be7002d184003314b45065002519387294a4f94cba940b8,
0x9b831634e05b5384ecd37d16328000179664716c611890c587635685756d370d734d5c5a96f58da2,
0x645940300a19c61280b44a66c028009de6e278e03a13b739f469d632c47e2d0005991c64d6c61277,
0x83d4f52db618400032779b89e380e84edce7d1a758cca384cc52e0f030004a66c030005c57b65543,
0xe4384209e001664716c611890c568641d67389e00008031935980c002779b8e04e13b7d163384cc,
0x2d0006d8ca7eda208ca0000d338561331c745a519394094a4f94cba940b82dc9e12dce39d4853a2b,
0x2d0d0584db3d1562d00071dd6208d0000cb6a8b43b556500f471d6133c0013c49840c10007a1c648,
0x80a480d434414c10013d3320245a5193a5293e532ea502e0b72814b305846243161d5b574cf0f1aa,
0xfd0d0cc000cc3241032001a80b9e433db10481d8f4d2001400e438420d1000170563e33c000f077,
0xcd12459262f8330025193a5293e532ea502e0b7345be71dc257d616843061cd2304e41c8327b040,
0x5214e571768ad5949a5193a5293e532ea502e0b7345be7002d0cc0012dce39d4853a2b56513570b4,
0x50d91651651840c178339c4bf6216c641840c40c0009e58c335991c5b1846243161d686415d370d7,
0x5b15c6125293e532ea502e0b7345be7002d178006216c641840c45e002712fd885b190610310cc00,
0x94cba940392e0b70e1080cc006f9c00b44f0004f125f5124005dc5e738e75214e8ad5944d269464e,
0xcc000cc3b0e9ce3a033000331784b738e75214e8ad5944d5c125846244f500d859d129464e94a4f,
0x8bc258f827634288dc350d1050e4000f83d42c380004e121b10dc000dc3641c36000335e99366951,
0xe8009464e94a4f94cba940b82dc36789e30b19c2842b700461322b1d9e65add328d8a7c0ce8a438,
0x794a759ccf74c39000ca0942f6a0793e61f52c3d000e885dce0dd3d69ce60e5400e4009591249974,
0x9464e94a4f94cba940b82dc360e1e278c2c8bc3912577611897983161d680f5a78a9ce538796a0f1,
0xb65293e532ea502e0b70d8383462e8f14e1b5f36b1ed7b02f6a1771ec7940c3a001b45911c5a83a,
0x95a51938bc94a4f94cba940bb2e0b72e50f0f400570496118913c3161d40574d839967449d49464e,
0xac0c000d876567124002f5ac5655a575870c4306122f5ac9b766368b14d2560f8c9470f80044d1c,
0x58c390f55c0e8e873837724495004f701be6116b44a5193a5293e532ea502e0b70d8380f96a789e3,
0x724495014713dc06f9841985d5ae2b44876565f00ac0019c0c65599595940ce779b8e5381384edf4,
0x240b27dce52011b1a55f6702b002719dcbf4b033000e23a1ce0dc5f2bdb1688902c9f73956357212,
0x57d9c0e4009464e94a4f94cba940b82dc388bc694451b5ccbb2e50f0dc000cce23a02b17caf6c5a2,
0x2dcb943c490013a25d4c4b03e000e23a05f2bda22c8e50e51146e56510376b1ae2d58d0a43a00069,
0x53a398b81934559909c51084110d0e178006b1804f04e0011146e569464e2f25293e532ea502ecb8,
0x94cba940b82dc5e4f19d57d4e6722e0b0d170d61360327a0720da034f4df8749a178003acee2b95f,
0x62831634ab1385e4491659d453622451c9a4621d28ca7671698fc2c7ac1911e3d0e8009464e94a4f,
0x16b611890c58756d67574dc3615c5004f178000e83e6bdb36d881329a217c23374495826d57983,
0x575e4255ff4f4e6500664f0eb3b8ae571c0198006746657066000cb0f0950013d4f8e67414013c66,
0x52e037d836515e983c1b26c0058c727d1e906c9b0003e6cdb6204ca6885f3766756d866258c2ac16,
0x634e592d5d5395c8d4d15644f62a42740284ec9b360e6765614f4897220378e75198001d89b88d3d,
0x3755b19800388e817caf68a2f2c82e1a5ae26c00198e23a05f2bd446c5b668a2f07cb20b8301a587,
0x80d3d3994013dc017635564767c1447413b7f5fc0982b001630d89b0006626c3e6cdb61385f5758c,
0x93a5293e532ea502e0b70e0668945f6da2f0f8301a587634e25756e5c16a688dc78c2e6a15c2549b,
0x4f45d19a3c8d407089c501c001c8767a466000df3d8c717400570b0751c05003a0002b0e85e44a51,
0x88001084110d0e104001753d80dff26c287b2451c46d3589e0000758c9b7a4791ecea01c0080dfd,
0x10422360e65853d72203345638f09e1c4793a8220014001dc8715610b5d88ea46038221d9f427963,
0x178860e8dc394e767e6756d8361989630b24f08c689b017dce6c413790af8bc954d8300b01d909eb,
0xe4b05395f6722e0c0d1565c592041108c63e8f14f46d80ded26c22000d83993d1b6037b49b10800,
0x2309e0006b58184629ac139b0578b3044dc790b057d9c4d8306b5c510443000221246b5818a578dc,
0x2786b58043629403455e39a3c370422c15f670710c1df08800125a9178860e9ac370b34d95b625e4,
0x12c9e1ad60629ac578dc2c15f6703010c4171540344e677e3c1c49e001aa6b53610c00181f50884b,
0x39d444886b5818a3715e304002c0a71243957d9c0c1df2d0421c4bf0023c921592d0001783a29c00,
0x889e304b029c491ac3957d8a670b4578302fd40319c53e8f11053d1b6037b49b2fc00398bf2fc00,
0x71dc05855c34c321256357d9c0c1c5105aa7b4951c87380a3c4f4350d105304005c5656514366438,
0xb040000400fd0d0fc001c5aa2560258c9b34ded1b4ce0016d34d635bda2260b17f8e44f49800140,
0x3540053948478d2002328c41d0d4000d434414340007a1ddaa33c004f4ce2d07a6a8958089b7a9e9,
0xd2020f1a86a829688410b1c57a4d120a2e0d4d212dac4d0d513a6e6c241074400011e90c8f08df4,
0x4b6b1a92cde4231897995b4d0d72d0001ad600e55f6299c57830634d7261df100e13916333cb4,
0x5a6020f0b453a348ba358ad4f095487904d22dbf0c18777cd58401c6101104e492d00012847924d5,
0x6fc2922de422c008f0b44f4ce77ced36c3059c6d619bf7b08b26e020f1a8790290f000384e40d163,
0x344824880a1803a0f08b25477390ed4f60258cd358567631c12343a001a86a87a77ced36c3059d86,
0x4f4ce8f0d171dc5584416a8d3255638088b0007a33daa32ce44f60226de97a8640f00012486571c0,
0x105c52091e3493712c3a000d1565c545441519ad32c006c9b55241d8463f0a0b40006025c8125c00,
0x1722c0c10e86b5815f1018a6715e0c18d35c9877c3c22ce158c972d0cb8ba3c0d202255a86a835,
0x300c00122464bc2ecb943c400016057d9c6f830634d18f034808956a0290d5e4521ac230a86103c,
0x202280956a94b1ea1077c24304008f03c4f4cc338db5b5df090818414b0f0003843c58c3c0000a,
0x390731dda80a4a5689d20b169788c10013d33045808c1255aa5b47a36cc10016326e1c1145378845,
0x6f8d70c18d500d18b8c18f03c5b16a611e626ccb256024f4340e8006a0350a4a8521f332c00304e1,
0x58d40809c70d1610ca3c7b07230400580dc99d5e6283d1ac3c0003a19c3d5700c1016057e6899d9c,
0x231e4255366a55732ce13e0c15007371dec584320e8004f6027fd6326c2834dec9146d32c00384f8,
0x344e41de3b0d0a00f8e89d8cb001610c8320003a0f0491000c5c88667c973b8dc39cb356d8361989,
0x3540033c3e6cdb617cdd8959d56d8c4f15d3b8d2000e23a0e52c8af688cf000e158c737b03271d40,
0x1b5c73463b254773a87a354e23a0af17db1849ea78c0e0c1bf354000f9b632a2d17dff374ab0a98d,
0x2bda27f82e0bc296298d085bf225e31cc7434cea7c09d55d4e7863e4ec26880740016326cd37b161,
0x8f0d135400808a0255a80f8e23a0af17da28bc2e32c0032d3d330d5808a0255a86a83e52c7a388e8,
0x345c7709610c9ec1c8db3783e6d85f3755b631d723474000e89d8de0013d32d6326cd37b1611b5c7,
0x43c35001484dc4b38c00345c7584327b07236ddb2a4d5000491000a030d257074354e158ccb0d23c,
0x4551e2f0bb2e50f2e40057c39670dd0c18d5b95e2acd58f03432e027d8956a03538d15478bc2ecb9,
0x50d9458c3f1d0350d40033cbc12440348bc001603b8dc9b59f2ecb90f93c6ccbc001374e5b22ec00,
0x6d85f3742b655436503f1d16057d5e9b59c1394e8b8d1355c734d6132c005959450c2b0ac00654e1,
0x4e0eb38c0012dac2ecd5001953843550d941cc770fdec39032501c70d4004dd4612cd20000a0f9b3,
0x5c5656521150c3839a3c501475647613dc390c321f5ec26c7288c237d1fd38dcd060148e035000bb,
0x50d941d03f0d40032c402e56057c39670dd0c1876366757a6d628ab349b26d5f607c1d6a13d0d035,
0x6887a08ddf880242f0008f2323394836d8e1b5ec7c9341f400378e11d0002f0353a0391000a0ad95,
0xfc744f47d2f16331473808f37b0951b63b1f40034d615b4bc1dced2a5d259c8d704bc001a86a82e,
0x2247d4dd460ec35001715959450c383985e766324f5452248f80d6326e127882c224006554353d94,
0x1f40064543655995c43b0003519c3d0304058267370d73755c57d9c6f83015d87635b16d5403462e,
0x565c590c418b01805df5780934e0df804660b066000670f40c1795c1015f9a1be7d540345d48b824,
0x29c9e25c492e56057c391ad9c6118a349b26d43061d6b5781f074d78fc637d93d0d0e68463c50156,
0x20d447e0044e46600066088400f07d5c8bf08800030225c822000660f040030975c8660007d5c8b0,
0x8bc2319a0958c5d4f54b8a0c631cd83b5611f4d18f0421c47d001c8710416a842256377fc281f400,
0x5860326c428f0d1720416a9ed8b05135e421bc89000421c4420026e7397e20c00100b96ec6b1a58a,
0x8bc1f0c06961c4920c89501c07144c105aa8d62c144d79086f7b49b1ca031753d1bc00398d877d3d,
0x4f54580d6326e127882c230004e5b0099f8255a8790a86108c1f4005c8b06ddb42c9a22bc7d17db1,
0x5a88c23000500c66687d381b44e16c5a9848104f2919c1188c3e8576c6321d9e626df77d02311800,
0x6f19c3d030409a1f5118e64f5fa231b41f59366804544460016c5dd846259a2a8a46716835d38,
0x67c042d85b61d8d54a13158946a1f5254187fe2c0a0718dc8c0003d030409a1f51f5936697a5446f,
0x2c9a2198af2304020c660006b1a58462a2f17c236ee0958c5d4f54b8a0c73a88c4e5b284d4523000,
0x239840b62c7144101c004f1b0075a84d88310407715c80b432919ec1d8070022c9085120c001bd72,
0x225612313c6c01d6a13620c41720d18f06d1c5ec3b4792240067da0239840b48c0014001d9f68051,
0x19cb95c8b26886017db12be2f07c301a42c61c49224e61740758c7280e3c0d0070013d80c9b01cd8,
0x2305155e2c105c5500f877c8b198004e94c0105d0019450d950e02201d3a5300411800118e739466,
0x3a8890022f0c01f61c664f1b0075a8255366a5573053d8096326cd37b1611b5c78f0d11980067c04,
0x41e4254774da026a56326d5789cea0387a799e704c8304c000c01f075876a0951dd368088358c7a,
0x384f81cd407b1c70c8890013c6c013384737b03271d40390776a1e4074106fc130013d52e10225bf,
0x1610c8d37b073230001246604d9f010b661d5723051239842254b840208b0411e9c577d4019800,
0x113c6c010790773b47a32043198002253d23d6326cd389dec7a46d06a3b900781e000852022108f,
0x8416326c0f61de72d40e10e2755c0f00012236337500f03c001986b1a59c8bdbf231c7500d11e157,
0x55d4e8ac12852064f40e068e17887303c0058c9b89de9068120013c6c01079077390ed4f54b1e88f,
0x124130115753a2b8b81a4f54b23e100481c03c00384e458c778523b0d01a0006b1a584671bf03c04,
0x3bc7c03c004c5063fc441f12e4bcf21a8130013d22c8f77d63500d371d6104800231c7500d12080f,
0x5843222984624411fdaa7b22c20c951c85195d367e1df35c04074a921d577ad699725a81813334f7,
0x655430e85d6ddb417db12c9a2524af198b003e2f0c0690b01f61c49048e158c8f0d23c345c7701c5,
0x529576c5b56686b1a4b0629bf8dddd0646235cb661dc505c418b012000672e57202860204465943f,
0x58c9b34dec5846d71e3c3441c001b004e2f6fc25055f8790950680015ca66c5a8094957e01300004,
0x2bda207c005bcb16881c0001c384c158d4880a320d0d171d610c9ec1c8e40496f2c5a2048004f48f,
0x255570481f0f593668433053d51602114120014820a3271d610c8d37b16307072808e44f443000b2,
0x624402a968370d72919c5a9387989b7d1f708db18305706800021b76d0400689225139159b56a004,
0x10d38111638253e808956a1e4074106fc44000e18a1541100083df458c43001725983d031935b184,
0x6c21304cb2095b16fc3d120130013d0d0e48ec77118009997f6f581519b26d54f2ed496f02568823,
0x1147d80993210450008f58c9b384d37b14b3306d8ec771f8134e4926c40455e2866823688b217400,
0x10044049b76d1bb231c7500d11185d07c3d9a045384e4314776a089158a667231150120014b33210,
0x1000e8850e800560c355475690450019e3b1350e8001bcbb5c81f6041a0019550d940fc3a06808,
0x191e47a47937cea52d541ec437b4960ca2c09d8d188d93c5481b630344767203a115324290c2643a,
0x5c9770f59a9a1384de04114005fc066f181519af6c9bd4e02568a0408e6816584629f40f41158c9b,
0x7b46e1140023a6861dfa0c13d0d2370e8005c96c0f41a0001a0e840030065c806000459983a0e800,
0x688230e83d2d98763462364b0114e64f54b552038a1630e800500c6714f1105aa8b0187f56326cfd,
0x49715959450c3801c3a1bcbb5ca666043a001a33ae71519af6d440528aa27c5b6118a069bc6f425,
0x164006a1aa7901d67041059840b431714560006c2ad8d150007d93d4fa24846092695258e2811400,
0x95a208e21114541660e255a8790560759c05984502370b431399df10859001514fa2a80c9a58e28,
0x720418b0170622217400689e408c798be227b0300742c0606e8fde98b0d80b441501c5174006f5bc,
0x7b0321b9c8760418b01706222060004f54b552037e96326c113f628174296a0797b0321b8d876140,
0x500180006c5b98d19800619896316b061a8074298dde40d0117e818002038653e1880058c9b37c79,
0x405d0016326ce134dec5846d71e3c34459001955c56565038164621983d5a1866258c5ac5d39818,
0x16c1850d945943f110660f5686185d2546a58c5938477550fd0600080a184f86a001a8074296fde4,
0x5c1a2848256c49016c000f66c4ddb5120576fc3a0003a389a535271519af6c9b51014a658bb3ac9f,
0x6d57c5183a0016326c59590e134dec230cc1b5c73463b2547716c7e16c009de715f06c0004082c3a,
0x71c43344238ee121dc7e0e8007ddf47e4234f4348316271d403463c118460003a07d7016df74e090,
0x4e66c04c006d216590440006c100440e8dd659374e1af6d5491196326c59590e134dec2320c52c6d,
0x5f157120000f66c4e1f77d0236c44815dbf1180058c9b164d37b08c1b5c73463b254771f84404c1f,
0x6c4408bc57118006617c5103a00195049436503f0e8e81d13d330481853810013119f72bc130019b,
0x7b03216c000305f2bc700dde35a8370020d15d396c1f8098570020b099a2838af15c007ddf44ec23
]

private def ch_4_1 : List Nat := [
0x16e17998bb4ddb26d5f68101d0798452811791e50a58d5a82a7be374cc460013d0d0e68f1401d9c8,
0x10c57000df868931bc005916a5a189834117949582e0e098570003a4e04626c800dc57255a86a841,
0x8482524e0b3a8956a87b044005fdbc911540947140de41e4750003d15d7f6f5bc5502568a2a08c93,
0x7883d5a8110016326c6f4f54b7d8572ac631518d3b8310c0216119c8be37044a14cde91d5645c1a2,
0x440601c06000463a0dd6586c2ed376bdb24e0408101180df77d13d0d0233986f8f22f6f4720b170,
0x4c009464e94a4f94e502e8b72e00603c1100001008035e1795ed7101c000ec1804d715959450c38,
0x5c86b465a9086716dc210003d498be0b000031ce5c86b6a42100067455721ac606a5f51612546153,
0x1291851910172069846243d2a96835c46001b76f5376d54f52514100005c565449165ad8404c2c,
0x825496c423010000b1a65bc570014a55db14914f15000449160b02c00172069846243d2a96835c1a,
0x459496c5ba17c04000460100c02172010004641a999b46ec6538563150044e4572c9a27e16f21116,
0x8d964f0eb021ba525955946258cdf8749a0440089466124080001195821655436500419d155c80a,
0x59845001e4060850457000ab2b58d1180037e1d2681a002564540a531af6cdb645881329a25145f,
0x7905d634166103104400875632806a0d0958ec5634460001656506250d630693d551ff255a879056,
0x93a5293e53940ba2dcb82e54c6cdb6204ca6885f08d964f0eb021ba6e44615d9550d4f1813d7fc95,
0x9680400046021bd6f040095a2654235c621114080025193a5293e53940ba2dcb8060180006704651,
0x5bdf702000010e2694d40446c519b26d54a659393ac1895a580203d0b17165543525149794f9760c,
0x315f702524241b153c090000c0b1716554365011384084e1295e85406000194cc6d91453c1100163,
0x51cd613c4a1151828c58672047d4694dc261251933e3a130090014d1423811400655430459438563,
0x24dbd6f1f60953d89025000af688095c565085944491650c3a5ad84625380c42f61d677dcd858d40,
0x50c11650e14a5634e0617dc405c0090017108512458dd3a1965ad844dcbb1b1b24e031636045b8ab,
0x204ca5153c6e58206a2458c9380e084f81800143525946e9295c172688e83293a060000600909595,
0x99b07f00b8bc6906c495d0883e5eb11c0b00018655650856b610dd3a1960c58d4e9af6cd3b5b8ab,
0x6a1674ed3a1c0d833d4051c4f02d3d52d457e918160090000b58c80358df8204a24e3d02c007f5f4,
0x7f495099fc02c009580919d15029124581807caf17da26c5b652595594215ad94611890e8310bd87,
0x61984105bf8bc0e231e372073500d134e2059c268d024051d405000651430e8380dd3b8bc9b0b9a8,
0x500007caf17da26c5b602d650fd9550d491213b4e8744f54b10c14256021100b001a86a8290bc2e,
0x59eb0380d7080d0008c1ddc739140060004f4a058c36164d37b08c1b5c78b4d18ec957fcab0a98d,
0xc9ec4d00d27c9c62a423b831104ae7140d0004991c3006c1d61c83105c52b8243ba4d1442d61238,
0x839084927c140019550d4953d9410c3f050e158ca00d22d0640d2301871e3b3440d0023c345c7,
0x8b02761d8d2ae241b893050183b89f144490500055818324cd368f0214180010c4c542214916ac18,
0x1da36068008b63c34456255ff2ac2a634180001a3996350203158344fa2d8f208064761c9ec16c41,
0x6a1aa159e40759c1c540059840b5df0c40d000957fcab1198d3b8310c02753a47191e91e50310871,
0x2835374e86593b4e9af6cdb6204ca6893c5c1ba6e58203565651430e0144f554281630d8184cc1a,
0x93a5293e53940ba2dcb8018672e40f028350100b03406000060d4125c565651430e022018002e40f,
0x1655ac2b61013024000040200d785f661014070ec0601009010000040200d785f661014070ee51,
0x629a15780f0018777c8d2a5bf04c005804956d5d63012000ab0a98d03c0011c557ac0d0017225c0b,
0x588d7acdb2740f000ee6753c060005395c8e44957c140001903e240363d925474f19d2b8130c430,
0x274140000b3743e6cc81329a25c05c7d0520484e03c182b94e052397015f500493915b60d89631c9,
0x5800054496a55b570146314e7263e05c140006b5798a0540056d5c60d8c725c00548d501eb36ce4,
0x1700d00014058e404c0d6c0302d99c57da19313c0664903400500c471dc05855c1256057d9c3d0a9,
0x2962406c005c80b2cda239c232c0147d05206800350d7580861240f0000f3a0e75c8b0034527ddf4,
0x24000604e5393e06d5f99d5e671838e5cc0c0a961d670641736e3851c170004973d5b135867acab,
0x259550d49331b16d4e117d4f58d694600d03c123ac1a3a03e6ccca281a24f0237d05205e259b449,
0x36c2716a380340005414684a20340002c3302c000040200d785f40501c3b01a56010674540a44916,
0x5ac2b610491ac0a00143524cc651b15945f53c613847439d185a5722c04b539480340f3401658413,
0x491cd2ece38102024c4540c0d000391a59c370a3579dc034003a0cf0e40b0000a4491602c0d6545e,
0x40537ac0e001955c565449161796b611890c46b61d8d59cd851c0b034dd2ae6d348d56c9f65493e,
0x4413e73103234080026d99d5e628d2355b26d431635492ad1686df60216f6881e4f8e32b1cc3ac0e,
0xe374d903d721ad8a57d9c348d56c9b50c01d61d8d5263f2d21b0a01c020981a268251f638cc4,
0x50c11651653840e4581c5bda202c080e4b23b8080000b5c83c2ccbd3080b001496c54f461243000e,
0x4657158267654dc0455f570e16f81c500e4004000040200d785f40501c3b01a5601009029195800d,
0x40200d785f40501c3b01a56010090203d0302c
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 613 77 0x800000000016ff000000000000d60000000000002c00000000000000000000000000000000222020000002000000000020000000000000202222000220200c8c4a008e1cae400100100000100000004000000004000010891888008080800811101900088880080010011190100900126050036224f2000000000000000000000000000000800000000000000000000000008000000000008000008000008000230021011706100000000040000000040000000000002000420000022402002200000420002000220400000440024402105900084092118000000008888888e30e000000011014c20000000111488000000044522100100009818e20000000001000100001161c5860401005440cc8410010410666666666000000000044444445004184104106666667760000000000444444544004404000000410041451441041001d19199999911991191020068011020a20828860a28200ee8cece8ecec00000000000000000040000000010000000000000000000000000000000000000000000000000000000000010000471400801040041060000041040861fc6464444444266626464042140010024650440004242444040114454018522263623624562644424424400664646006444440024424500399b9999ffefe7f9f07f0bfc7
      ((0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x8521f626d7002d684ed78516462404b58005a49a86404626d7002d5011936661ab58005b572856d5,
0xb60006d9b4416d9000f63eca26d267075fc805c5b6000b59d4b621364d9986ad60018963e19b6000,
0x28ada4c53db22c96facb97580b6000409fd6dadb000a2715fc99c1db6800161ebb6165b65c8725c6,
0x711d82a9ac4a6c86a95ba068204eda001314f6c8b26cbaf8d3b00d134abc338cf341264f400b62db,
0xd0ce33c33485da000f640965769b07642975de270d3d00131b22bdaeabb4f531001c6b68e9409fd,
0x4f1de1957a3cd512b1da001d977c29089d7771ac70dde5e9da4f151194ac3ce6100180b0261346bc,
0x13d2889799e54075be4dc4c76a0793a8f6a9a7415da002616c10594dae0a42275ddc8e1da70dac,
0x6b904608c08ccc00010594dae0a5d78e1c36b1de5e91c52475b7000b3eceb3c007f6012881d99e61,
0x302bdae95bafabba09da30000b2130b2865b36dc6c1d977e4a0a5d76b00e70e767797d595493ec75,
0xafabbb00d3af0d1348cf338d049934000a666ad8b6931b46614f4a225e679501d7f1be4dc4c70acf,
0x4c49b64058145ebb6cfbb6601076772d9d770d2c4e6c9b2dbe701809953d00134502c8af6bab26cb,
0x34cd134abc33cce3412676800725ff715fc076775957c4b93bb26cbb00d134abc33cce3412650000,
0x1c6715fc7241d5967750000af6ba56ebeaee824f5c67689b640587ad40b653d0012e4eec9b2ec0,
0x501829dc00412b12bd40000c04d13db212e26d90161ebb6ed9501c84b2015941d3ee772d9c375d3d,
0xb22bdaeac9b2ebeaeec0344d2af0cf338d049ab1002773bdac6c9d69dc006d1ae7ae3105183a4d4f,
0x6b9eba463104e93498b78153f58032a1ad8002ada4cb7498006b1b2758d2000d234126340004b139,
0xb680058d88141cb1400037cc43e2b1002134fd4f365390012c4e6b1b22c934ecb4b000348f2635b4,
0x1a969aa843850b7c005d2dd6a5a67bade0000373eda6618884add001a9699ab3c2dc0021686ce1,
0x8793cb3ecdac6c8b2ab1002bd5820381c142de114d86312e35ac52604ea920287b7adf8ae26142b1,
0x142a1aa1925b1b572ee0001f27bcbab7c008ae267496374800ac40468df27bcbaac4005ca105a6d1,
0x710e9b94006299065cfdb9000b2ecdb34004b129504dcb8c00011ef67996a86e2002a87c5b5b8400,
0x6c8f2ba800745e8719d1002bd1fa076a6e9002a840d68ba0008661e26ae7000dc36d34b9800719c5,
0xba9dc5a8f27c029781c4bb400bad9026dd57f5c6715fc724c959513bb000745653fe1d71aeb001b4,
0x3e0e637dfc184c632aac8e4bf3c467139d939800baeec6409b755fd714e07f0f8325fd001b6b65b4,
0x51d566e6e600132515b9514006a5a67bae8bb0003919e82e086d6e6000c22408f8d4e7002e639d28,
0x5b003bb800825ce5aae6000ba1c50a8e46974800a3a805cae674ada142123919e74ce4002ec516e6,
0xb998d391967ca9fbbaec516ef67978811cd6d4e400147559b9bbc00bba2b89850bb800b68508499e,
0x44cc9bb8001d07344ce6002118689a4c1fd6daed7ac1416293144ff3f5c631474771b23b0e674a05,
0xbc16562a0d725c6bc4008b1c63e513715fc326f0001b6bb5eb2de93144e6771b23b0f2748c1315fc,
0x3fe1d71af2002c84baf1392134cd46364e400199844e4268167ad30bb5fd39000012055a530372ee,
0x49ef6000b7bcdebbd4005b994016f4000f63edc57f06e09ddc8e421bcc00015c971805000647456e,
0x4bcda54800469173788446d4e5486045c00a9a4601af900175671cdbe000aa92f182f7001b56a5af,
0x4b2d2b3efb002c066efa000f63ed10379100016c5e5105e4005d59c361cb360005702e4511400142,
0x736fdbf4004b2fbb36cc799b46d8d23cafe001344b946365460020400db5bf4004d12e4e6fc00131,
0x20f889646240488800c05d485d936260fc08005c8a574301001b56cdeec00008561a888a5bfc00,
0x66a619840062965721b6349e1c1800c0a22c08005b99472305001b6348f2c1000b59d05a56485303,
0xc2c007193d3ff0a001ccc1d3d0a5d73fdc3c240062965733070a5d7789c3c2000765e36c307000a6,
0x5b5930113b00169269d0c34007521764da19de770016e6530b731c6789de0a5e07130c001b6349e1,
0xb22bdaeabeaedda4b8005c8047419363edf87996596834b9a79dc0060d3b62a14864589df0d84e1e,
0x8516abb70d7ad0584e7776800c31346d8d2c11ae6d1eb8c53bc2d2e59614866e6161c63d13b0012e,
0x1e1596145aae6bb5ebb6dc61601459dc53d29398dc4780229dc00785ce711b2781dc0a5e100165,
0x56ec0a14d1c3b0fc422d8bca4768006e5baaddf157f1000228555b9c3c00565225c4a473dec69b0e,
0xc400057d71af6c85170f002288b62f2930e001da5a9d485d05686d664d8d471d0894af4cd3faf6be,
0x6d5cb00159291ecc49a6a0e88655a973688002bdb2156c48006e5ba7c711000f27c1b2771c478029,
0x6d559001ba56712655a6a0d59001a2680fa688008220b6d6080030fc468872d9c68ae17340072dcd,
0x501a1b59937422584d59c39a2735cf264a484959001755c61273400689d3688007360868959ac103,
0x4b9b65661962965785590027762a14bb5eb0581480e9376b1063559c36138797264c045640075217,
0x8516386e2164e17870e17680067a12671a273e1b5a214621a2001a463a2068800011d45c9a100134,
0x82dd438703871cd0019c692128959882c005c5cd849d05a214b596385eda73400685a200d7184968,
0x5a16c849a2001a264c0385e1c5a2da8496c68800011d45f96973e13386d5871cf001da84dcd73c03,
0x64988849cf001a085e1cbfda464a128919c666137340073610855cf68a1388d69c3611865d0b76da,
0xb55698ae1e8998858c037340068a1674dcd011d473da1b56108561cb9d92622126880084e225a614,
0x8719963e1174c0000dd373e1289971857035b22b73c005a210853018696364e2b73c00011d468610,
0x73c00735cf85e2db5993b5e0f8bd8989a20265cd001cf74e2676ad6b55d073c008ae1e621da00303,
0x609e46d6c08d8263c083961a20000100ad4689cd84e228a1cfc0e2b5b19200c030021788ed6c3a25,
0x79ec009a582288b449cf0029104e932dd33af56069a86734004398ca4413a4cb74cd3f556bdaf985,
0x12bb3ae384800615e479c1c9608a22d1282c00af5445100057d60511da000b74cd3faf6be615e4,
0xa819a88400bd2183fca6890006dad96d1737c22100064bc8ff5b9944ed296d9e186c0024cb875e16,
0x9ddc085e08e45f414fb1daf4c3129884007f241960928c8378591222a7006c6686e39b962488606,
0x884fc69a86a698c88400885843c1ee6ad5c940f732221001b36993ea198ca6a0bb36fb84a211881c,
0x8b400c30f63edc56ea064459a8ac0018827772d9085298e70c17cfb8a00072f00611f38980081da9,
0x88621001c58199aa82af04e916318d43a968ac7d8ac005cca63fdf471a2f001b6b65b4c112c5cf10,
0x129c322f3ecf68adfc1bc1c09e28791dc614217614e79639898c557cff66a0670a405710c576ca,
0x439b34fa0bb36cfb4a28716abad4138a0007f01c09ddc084ae8e4f13145b3feab669c278a4057a28,
0x102415a7a198c439b34fa0bb2d37c32288a00057dcbc01f34f98479034072588ac0081e866a98c,
0x940005cca6129f43fe4170dd709e2800221b22c96ddaa8a173298628bdfc7d19471ae5781e20a621,
0x609a5912cd1eaca910008199a636afa4413b680070dbe3fd9a289e295167a2000b22c9afacd82ec0,
0x9d8579688789535de21001d776c2909cb8095d96b24e3e2336c18d67691a185b6990a438f02b8b1,
0x7bcfc631a6a1e28001cf7ae2d8ae076a6214c52cc22fb8a0fb3d9ae942da911c33fd9a1324e8c86f,
0x9303a9567010d11001eb8c69368813606914e98b910008af002e93e82c34b3658b281c7907e58184,
0x44400444fb3f4a6444006ba44c02284fafbb3a0b0d2580741c791843f0fe6e9814463366825315d7,
0xaf87e582fb8a14eb2c344de58c30623edae69e44a1e2b630ba7bd110020bb0228001294470c4c708,
0x6a41c792fb84aa2610623f902414c865c5f8f2098e492045d9714bf928229e49024000446c8b2650,
0x240008860357dcb445b68b5eba4da2910ba04da66b691a0d8c62cf17bd3a582c882c34b2aa6962cd,
0x4a6cfb495262e9104e93c0127521b832000240a45c4fc72da665683a0300631f3a69cf2ea03581ef,
0xaf6c8afd44b2a2829171b34fcbf6fb321cf7adf3c0090000c88b69304e9162d524bcd936b1232000,
0xb2e404ddc282c005cca6745cf00218bd5a20007a2c63f538003ecfd29911000a45c5f3c00c800090,
0x930f15dd4b44c81910004ef084c63c0030c8be2b002f4c1628001eba4edf04d8ca4621002c8b255e,
0x79e3222c923e12b30a88002bdb79a96991a538f83acb5770ae940001498d9386f09dd7771c32b9e2,
0x7906f28a00598859525000131beeda70a44a468616e50b2acda206f52d2b35644001fc96241221e4,
0xb2a50a59c6715fc3fc1d1bc2775d9a2892b801e25f56644e6210e88002d2b6acf719c57f2cd3fe1b,
0x340008f2dd8259a636afaac13a20004a63c444f691288b7696b6a44001c2715fc9006f57600b7400,
0x70c4c3fc230001c1bc27791d77708870c2196de28e48557a008fc2308c00b2cd3b00d1af0ce33cd0,
0x7ae2d912c8af6bab25aaafabb4150269e86341378f2884c6fb63496b360970823962532202975e32,
0x86eaf04eab335b07664400131beecd34c6f7f258221e479cc222cf852c004ad4b354d30020381cb7,
0x288e05991398843a20009101c1bc27791dc08639314c13fe002896621654910007f2587148879064,
0x3d94b94244b36cea21fc71606668ffabc13aaccd6c1d952c000741c1bc2775ddc08639314c13fe00,
0xb84003e20032688002448b5b6a4eab04e50002ae8301366aab3fccd6c1d9910002ddeb8b5298f111,
0x8301363691b60006dad8826d8001c6715fc3fc1d668a2132386b1dea21665f66244c5975cc910d2b,
0x1644375ee3000513658d25941825e1719c57f17044c1d9885910dd7b8400c31113d9aeb8650b62ae,
0x8b5b6a4d0540813a46e1aadc6715fc86de4a201d59a57216cd84ae35b99478612000ff288e098913,
0x4c52cbecd3b36e17f258221e479cc222cf808c00070c9790f8221662165bb8400c2306b6000b6129,
0x7710f1d0b544ee10017258146848002ddebba9dc1d0b844d4b002c851946002d308d60b22ca52e12,
0x399dc962ea7ac0979071c1400a10ba161ef3fcfd659c66d283a71a7bf4003654b80e12012216d2ea,
0x79cc2028f89148b246698c406b8400b86135cb0168611bf70580cb752deb396d9394001f93037061,
0x75ddc635a7825ce6ca9c329fc3b2581b167b86bdba5a63c1ee40db15c6a3a70004c12812641025e4,
0x4c0617f25830de40269c002031c1fc9624130de4124884dae1001ebb7c58059963fcfda468371874,
0xc14006d2ea770fd1d0c33e6fd001a174ee1002135cb0168611a72d96d2ea770fd1d0583e684b847e,
0x22e073e1a9bf5eb093057c95dc38749143a0e524c14003e4ff44ce0c380063182a1a36698f040c83,
0x3170f9602608639c4400221e479c267f08b1b0f8576450e8394930f0018f61611791e7071fc96035,
0x3e4ff09888c3de409dfc30c26002580987009de47710508639306885988596c2600074771b23b0f2,
0x851593969cb85334febdaeabeb02bb346bc338cfc140458203099ebb64707f258bf5e42202600311,
0x2649cdbe4900072e0857d1f0018a59405394004cd460ec000bc2e47c2f0003b0e8394903900210,
0xf03d4943d001ebb7df169a8365a1363d8ca1e9c0014657d03ac1b57c4007b9f16d5460021849124,
0x7f2fd002e76d9b4c41655b92ec1400396f44bae700214b9c30000300bc2f0015f5695c3d6b0001a9,
0x10a32c50003fe1d3f5c32d9d7c4c003fe1d71b11002f037110000f5440f5002134f061c3c0031efd,
0x3662cc559a723163181c841e55a717002588056ac58000ed39581e5319fc068c29b50d6fb1500058,
0x8ff1c000b92d513c6c00667196199a4e71a001c88056a226104e4a6c64006409b807180019984d3f,
0x80e07b362c904494daca2031c7bdc2c6dd73e5c3c6800b22cab2800201ef1b639c6ddc1a4eb2c47b,
0xba374583c0b800225e65aa105cda14e71b0031a8458f64058c61eb84213b453c806845cacf38809,
0xb3ecdb2abdae96081ebb6a42e8fcb22d1eb0f0005766901e8769ade019ee40cf05a15c532bc33883,
0x722015a973841160019066a1129400c6804c6cf63ee18805c263586642117999a59d39296105a6d1,
0x86858c52842271b0260381d399059385e1c5c8490f1e54dace30acdb28f820073770eb2ba69000a5,
0x5aa10853069a6de7421c5921387f019a400b5a17c04e24e719791e78b01a700f959dbe952de00211,
0xc5603702413e5136fa169b53830ade00301666100131b7916918d3cb78007421c881648800072316,
0x6421186706882d685ce28b2de9616a1560379acb61aca79160c5c049a400b7a134fd39225e479c1a,
0x840044f169c540084d396fa549b4c2599e5c540096272619be7901a97f0184e6d5a4c2796de00269,
0x721e661a69002019c9869a4009a6016421186706880f6862d685edec55e40f03c0001ac570166463,
0xb4000b02d4782c0017f209cb47cf05b0546d555554001ec7aa1f15000b42c9ebb7800222589a56a,
0x430828dc320c520c58001f08146b170002c56a644782f1e64849481c58002208b79c8b002659908b,
0xa91d1dc001e477420770008579c39921a53a8848d82b0a91dc5c007b8f069716a3f179202f5702d,
0xa4038000fb43ce24200014c3e8c42b0002b0a91d0a800c5e64994880e648694774795a72d818d82b,
0x1a81e62a42dbd1e400a3e901fa65001ee40f1657e5b00185220850116959a5b4740079e650e02c,
0x55d6261dfb6f1bf7756b001d363e1156198560006456b7edbc6fddd480006d30442c000c83148032,
0xb09542dd1f5fd8e4790c55d5c589877edbc6fddd55000694829251e430fc571cb4815884d998458e,
0x16b3b42a9255474d8f8451e57cfa556109601c4800072d7f5611e4811e0021366611a1028765af,
0x925a50a91e0015f3e9035b1636bec7b0ac6b1154001d363e11551553f0fa4795f478008425807154,
0x608870c90e7de65568e800087210e821c000b290698328d91e84d99a102876554519ee7df004807a,
0x20e640b082a3d0e4307a208006083243a655691e002070d47e58004615e479d1e9902f925a50aa36,
0x3c15f694820110c576480e5e722085476136856f97c82000f822e5b43000615e70e6480bd5c47a36,
0x4780066684a2cba659f57c9b3438003e02d0bc7949481921a50a8ea8dc841e40057477430007b903,
0x4008a0b00072df843a1363e11a1d8b6311ec01f52dc5b152108c9f3aa8a4a881e045d9290007aedf,
0xc0ed584c2c002d6bfc303a1a90f48269a650b0791dd0c0bc7b010389902d615e40d6032915a57112,
0xa428f0b5e70e4359902f921a50a8878d836000340cd210d4006942a0a8000dc3648c2d0002c7421c,
0xe0000d6640be496a5ee40d5f0d4006942a3c0ed6a6070e2368dc8c0a80060832466901f438001a6,
0xb43888164051eb84e8c5b61504e5e5c6a207dd98d01275c25048008665696814055dca3022081e0,
0x2198801f002be56ec10b1d4b5d800d82a0d60381e8f6a43d0c9ee40cf08dd6820e640be480e5e7,
0x2a03fdc30c800c190bc4e610bc0009c21770210002118a394145f0b4002bcac404f3598439982a,
0x51133360380011f0e038000c85e6080d9980e4006718e0d95f5d9220e000c01f30d8004f59081835,
0xe12d4eabaaed1faf0ce8998457c3d5697fa16736983340ced451a9696490f400a9cf50f4000e2bd,
0x2b133af5f16987900228c4477001ebbb5cf8a2f279111c44f686053641c525ef380c0595d7721839,
0x50285630790003d0505880c77bb5b6a4c7b444ff1e43d001949dc7b001c61d1dcb99b265d9da0d07,
0x3a502711e01d88700167715be95c83002c0af0ce344cf04812001d101590208007ac1480df1a4da6,
0x948a4001a63d58b56a852280005c1075c100003d0eebdaeabe56ebb1e6ed2096a5de2971812bf083,
0x264002913a8998457cc8698f55697fa4124024a4000ed40da56a652320006383657c8a3b503695a9,
0x99900c44e84b897270006ead952100000778609771a753a0002660840cfa6d5924c8c800168265ec,
0x50cdb43800c35d485d89430004a548358d6001344b8583a00083e14050c86ce044c98e648f53f89c,
0x4391972e0458c563f09c0018e620fc46400050c8450006ce044c9274018bc46913a0d61610c84d30,
0x4840083e1443b0d7521763d937422588c3b548da0f5486d70040d714800084e1eb596d7410e0009c,
0x7f2f7488000510c84d3036d5648592678fc3e8047516d3861c4840072e085b1783f0047419338617,
0x3a2d9bad200015236922431218561a84d3036da15599e665cb74178484008429114d8d522066d5c5,
0xb66eb83e1443b0d0edd485d93480003ecf62712d4bd206cd27403113a1523585827000481214d12e,
0x4c301684db6661787d43740e55958ab65cc4a435718f4711c17609c002f4c32d94a521001344b8e8,
0xbc004812d2651982099001206d70040d714800049cd6480006cd0040000271204860f8561ac0a13,
0x5b512002d638512448007521764cd60013249cd62640083e1586b020be13c061f050996cd3249cd6,
0x4b51415a143f1631c8004816c840fc44b0d88cd64480084d30b46cfb36c0b06c24a073359127421c,
0xb6713c1a0f8510ec343b3582f0002f1cad916228c4c2f000996d5b3c01033c1b1759dc6ad2a1c912,
0xc0610b5804bc5694b130b450b18de4b3ecdb308879a6e5a89c002130ec7200016271314b02f4d0e8,
0xbc2eb388f6861c5488004b10bc1acfc4ecdc526948400c36e184114001d08716d448008461907d99,
0x48d244b12142f06b3c61319e4c4ecd26ecc2226e270007f6ed49000840617f121c15226d82648c00,
0xc059985e1f7401f486edbace526d3d8609c0012c42f06c4c9b4f618484003589c44ad60c1144c2d1,
0xb5e1586999624147429350051c28fd3fee61d1dc68db241cacbbd9e5e1cb48c002720f8561ac09a1,
0x2692a002eb6d94548d144c124b5aff098e4a06982e8677652813925001d044a155c924001d485cd6,
0xa07176528b09b86bd096add66c60451d9b51400012df6093a001a15c982b7d2f0020f8510e35912,
0x3ac7375ddc70c69b9a396345eaa554000855be5f520003c6a9636e670dd70a5e094cbf51c00615e4,
0x14551e65a955614886866e55c007926f18d55001b6349ae8c52fa393a516052e87179088521fe,
0x35ad762414b4693b3d40b36cc609808c66c6b82b0011449130b46cfb36c0b32c155e10a452f0ac2b,
0x452699ed54001b634b043b154634963d2e6988b47080e91d14000580592a4952cc18fd3fc2b75217,
0x2def14b130b4693a3b0618de4b3c13b36c0b0488521fe3ac65324737f1d777069782390885e066a9,
0x30958000c9319e43e08556000bc0db55c004d12e1c89c7ac2b8461907ed666617011a1816105a4ba,
0xb02c002ca56158001d35a404588004c2d155d2cb3ecdb31e65a8f659d70951587f2722208b790f8,
0xb31e65a8d1614886866e344007915518cc684718344008a15833c00af6baafabbb02c1af0ce344cf,
0x7bd6d00313c609b324fb860f8c38b675dc35ac007ac1480d601fa9c58c004c52eb9d57560004b2cf,
0xc60a526c42324c6722063ecf63e30e709675c0e070dd7950270960321a355807e54448a128b2e94e,
0x3da017bcf87099753a8b5e400324c63e1e97a9c05a8f6709762e9ef6594ea2d78001514d8d75d800,
0x5e5c07a4651ce554d89e260d73da01709be65e60a357013c4e7a90a0908e91d78001e65d96a2e873,
0x2e418d0403da0165d8d60e8079976699675c0733c2549ada501c089216d00016052035807e5e1fc,
0x40dee3e1685d14eac97800199845635ad6d3f4ff875c375ddb0a425765c15e2841fae980e0709c15,
0xff875c3701d70566b954655e400799765a8b71bdeb3ecf686201459c265d8d3fe8070dd769873,
0x2de11a48bd7057a4d8a92390a5e0003242775cf8c39c361c005e17929516818c909dd73e30e70d78,
0x3e1c3701d71cd7633c00011a15820381da95e0553ee1861d169064e3ff135e5eb65dc375ddb79814,
0x1ade4952918fc1601e845b40058ad133ebdb3c2cb36c95e1995b611791e758cc67f16b458c23fe1d,
0x5b573c4deb80416636915b4007a655195910009805e915e000799765cc733da013e1c259d70634c2,
0x55c008a1574b0cf841a1c0572186117f116960fd3fe1d70dd75e16d6148b790f8308cf00191701e6,
0x2e706394b9001220f0fd3fe1dc4deb70dd74781665a91a0d8d69a012e6037c4b90018522de43e0c2,
0x7f611489fc38999a20f63812200210686e1c0572186117f2d1961572e52cb9d222e400b3ecdb2abd,
0x9890a2a480a4a8706eec8d41311ead06c0080d601f8046669c8456b5ac00155878616d002e7baef0,
0x76de6556722dc148445a2f5c159d366670118c4b0116081e416a42e23a4306cf83ac8106c002857d,
0x4892cc1acf06c2c346ca06c00b36caaf6baaed6b1556d7f0fb3da188043c7098d3ff135e5eb70dd7,
0x3e0eb04c65324737f1d7770698e45e066a963496b9a62709c3038f491ede0b800560cf4d0b958ad1,
0x5a88d000712e9e4221483e0eb1cdd7771c31a6e68e58d17aa9168006646379205220b72e948a4e8e,
0x7f1d955cc2090f8235c28fe470184097e5351ca06344ea06ecafd5423400b998d65ea91388dab23b,
0x2a687a4aec17813498960002c4e92fb22cab302e8441416016a38ff1692881596615e479e9f31828,
0x4d86312e358e096324270858775cf8c3ae6a6c4d110a1296628f967258009064e2398d60eb142880,
0x53184258006d8d2c110b7acec6ba31236cdb2abdb24960119958e11234005c96080e07154b705211,
0x80d1f1f896819c070dd776d760a5d9781c12e9b02fcf13b10a37ca10018d65e8b69919a8592678fc,
0x5b0fc38437530b9000c9319e43e30e7a4a1a107e80e071bd875da066198d65eafa0013bb0a100014,
0xa01a62e41405a0347c7e46496792a8a84716d592679f53e95f25800a107eba64140dee035688caa1,
0x75c252840001199844a125a0633c2975dc33fe4c26e4e1fcf8c3896001d9c1db05aa5333c0063597,
0x284001bd874da0635d8d65eb6a0013bb0b9002411000d9398d295973fe8069aec2e41318eaf8d5c3,
0x5c96080e076a4b9904409398d65e80a49a640dee5a174a856c3f0a1845992a59883840000147aca1,
0xfd3eca55aa06c1c2975de270c96002cdb2abdb24403f4fb2956a81b070a5d7789c3100006b896,
0x935a53c1096e8a10019918c4c792058e0851d5ac3e0eb828651a5a998a4d039a5928f06c1ba42485,
0x3e5e27097059e542161110a386b0a1615e48c82821400012055e87544e0a195a99880e929b042869,
0x3f0fa1f47d000c279088520b900206214cf21400184c9319e43e18522148010a10002975ddc70cff,
0x3e07d1cdd770c8500004686052e4f81cdd770c7d2dcba80e0a6a5037b95f34400a82af04ee0bb207,
0x814b91ccf83440066585516117ae3203db3c02e8344002158d295973fe80698d16159f7914930871,
0x7aeaf6cf0004ee834400011a1814b93e073771b13c1b37ae8e2dce1001d776c29765ac6c0d1011a1,
0x3460633c2975ddc70db13e5e23c0ea5c1676ce548c48434400634a565cff345c33858567de452471,
0x265b535c711cdeb771b36c4f0488005252835cd70008d4d0400b2c8259ae285fc216bf266c0b05b5,
0x42deb3b0712dcbaa3a933aca004c698e4c131131aa51445000615e4308f8489b63490b7ad4551400,
0x22c7375ddc450998f1226d4e16c4f03a9b37acba3ac698e4193125f212316b8fd42019001b634b04,
0x66585845e4be8141607b309cb820fd3fcf84357e3047475d3a47a332441900145011a1814b93e065,
0x790141607b80c28781f13f6e569ae6a0d971ec00afd54b02c10652c4a4db6d943bb941bc6ed7aeef,
0x12c4a5b61ed2e3909c7aef166585845e4058710a1d9a06984a04e2100036d43bc6ed7ad9961611,
0x1b634b0442deb3b1ae8c53a4bc2e4c52e1ec2e0002e844140585880df1a38f46985aa7e056582e,
0x6989c000712e9e461404684b93e0eb1cddc1a6393105a6b87b4c48516800304c53e47b000fd4205a,
0x66585845e48c842308ff3e10d199c61cdd7175f4111679888500004684b9435c58358d29597a007d,
0x7ac9cb46cf344db214fd3ed0f2949b8446d81863b9639064006b885214004c54336c9c0008536c9c,
0x41856001f16982e002d685c30bfc2c06ca1b22ca7f019842586855706400588192102e4d23c35c5a,
0x70dd776de69c429781c15e8be41c5a001b68b693145403fd828c5ae4b07448ddc4b5326c8566e5b1,
0x3ccbe21400211eb8b521168db73d3d8b85a000141605a8b456a4cfd14484002eb4b306b3cff876cc,
0x5bdae99cef195ac758f32b05a001b3c0103481684b49c002eb7997a5956a8b8ff9c5c375c291cde0,
0x788f40a5e0710a10002ea4e8350196194001692935c35266cf6d6cc2149c7ac14a4d402bd8240631,
0xa84af662823f1ec568e1000a1444ffc29ae316068cd8d65d82a01a6466b2a859e2e4005958a731c6,
0x47c150001405a0347cb9c21113fce181b0970dd75a8293d8cf5c01d99cb90018d65e8069aec46698,
0xa473095d9781c13ce336c0ec1a58270a3d5a97059e679741d7f2536369501a3f1ae7605c1580ce1,
0x6b815054002870a3fe2f7d0663da675c017003083fc1581aaf6359704cafa02eca6015001c375ddb,
0xa3501139d919c4e0022d485cf3970a86085001eb05203194650012935c35b3ecc214b97ac17c2111,
0xb22ca0501616130a4d4014596444ff1392cb3ecd6008413800baf0a199b615ae699ecd6356fb3ed0,
0x926b7574af40456002c8b29304a6cfb358005415002bdb22ca4c129b3ecd6005a14400215eb196bd,
0x5a907804be0727b16800c24cf6c01d3b2675c05a0018d65e80bb1a6466a1aa19e661b53b5ec6955f,
0x538840021d70dd776c29781c141cbe9ec1c7f27a068a799c670020670dd776c29765e07045a7217a,
0x52b97d0af5a9014716f2ae67168001591f2140070dd776c29095d97063313d833b151708af41101,
0x2870a05d118181480c5647c170005ab6165629c816800444ff1698d65d9fa028dbb20719dae21085,
0x59213b451249215869d4b5c4e146baaec65056be0495b4f28204c17b24d0b3537b3c15001290d45a,
0x9e29040473331dc7824c1a47c3b8350019d294773fdc6a78af4056699844279d747029765b005c00,
0x65228733070a5d7789c3144000d6f4c304e00017819c63fcf986de428897709c57f2549001d01d5d,
0x108f6708979985675ddc70c0e78a4c929776c11c1d5e093c69204f3168000a42533e35070560016e,
0x1ae168ff70dd776c291cc56765e06b30733cf3035b0084ec5c167074be70a7898e471ac0d0009b,
0x3400765e00402180c09a41a6169a940dee57c670028193c4f168003fe7b70dd70a473780f32f856,
0xa47575d01111669986700206035c85a9773da017097059c1c79254999be9f0671d5044058c53a85,
0x686b9b4069263f90da50900879cf03b68c6d4372a13e090005746b8fc6b001014716627a6621000,
0x1ccf32fa7a5a89e29de6955c0090006b9b0210af16e9ebb28d70dd776c11095c18d6333b01c7f1c2,
0x138009fe30071c09f89e29e550dc00138514440d6359d29597a14ff69867765e009230159c375c1c,
0x6b9b0210afa79c3701d7094bc8ce7060c1d29e53138000df182949b0741c79206720f67017021a60,
0xa8000de2e26c37000297644e8b4b68a111138001444e4444e000ff3e4a52889781a546f8560004e,
0xaac8af6bab26beaeecd0482a000d3af6baaf95baec790493f4e0d554c4e75ddc70c2a0dd0b1469e,
0x8d666069669e0bc255d705c004fecdb281756c4e002c8af6bab26beaecd004937b36cf0dc004b2fb,
0x635978cc4e601829590405d33af6baafabb04817000172bc5b56eafa352b05018766ae0449e329fc
]

private def ch_5_1 : List Nat := [
0x44477601ae316568cd823b9042f9e08e4750a2b9138000a83d718660dd2981acf650a5444776b8c5,
0x2f8f33b87375cc4609c38ce066b99d29630214004fd33af6baafabb048840003d71a066519d2944e,
0x1b49e002bdaeabeaec1221400b36caaf55b034790340005c6778085b36caaf55b1e4240900060256,
0x1e6c61770709e765e0040be168f33b8c463235bb048a005a00075061044718c6089fa34488ce31,
0x602561a8a179b18169772649e781b50849ca4c0d001ae8e1ac77977279e033cbe070f33ba35310a1,
0x54e2d8a3133e4a2c508625e540900014511090ff3e4562949b108979980d34c8554d383540d0000d,
0x56c798b628c4d112949b16314755c83d9c25c167b7a3f9515d01d01a30af158000a8d3af55b21479,
0x41c7375cd270e30284002949b108587aedbb6601bf8978a2664449e169e0086030e52d0e05a002bd,
0xf33b8c4168001dcff4ec240000d3642415acab3580b3256168a13fcf48a0d20340019de02f8f3,
0x2a13e2300056c350d4004ed113e5ae25dc570a388d64098dac77977168be7807527901b36ca574a1,
0x279d9780102f9c4084ee16a93631828ce341228da004f23099271b50d400bb1a6949a53c0ed6d48c,
0x6113e138001644375c430004e86de4090a526c42818a18a0827fd115dd67715fc99a631a835b2acd,
0x7b9685c6a22300040dee57c6a001b5bd9af94935695843b45a0028da004f69aec949a53c0ed6d4a8,
0x16cbe00290a0e8056c52a94b9002398d42180c3e1aa80698ab001c4705d8284001205f8d49e00103,
0x340d00009f16d1c35c00060aa765e01682147cd0001037b86a80d685c414085eb782a1148184108c,
0x98c9e01cb9018d7342bdb2abf2652bb36c06d6c1271ebb0a31052c36b6c53203d001a62f9a981e81,
0x7c155a60f4a9d4b4e23b4acf05c0d86c247903d26c42818a1778e95b9775c167715c27f11195240,
0xbaec0b06c2b0db8b1712350c80003db5a17bfd69011e5615e40b0d386ef271a06b99b60f4007421c,
0xb4e233fed205cd0002bdafcd34acd5321d485ed66260f865d04a824b4e2305ed2320005a70d865e5,
0x8898a0b0fd3fcd36359771877316806b82e69a3342d821f5ef2e83d001d485ed66260f865d04a994,
0x927153e07375ddc0c9d21e000765df0a4cd771ac748c80003d294c834169c345458a1980c04741e5,
0x44bc8d4f8319fc30832001ef1e0e1001df8e0113500004c5b7bc786b1db70dfaab96a3400042878,
0x2e87d340008cc32b2acd61582791ef1c45b1d5d98ca8d044320007e3428d351ac384ba1d5d90c9d7,
0x342330c9836c1bb765500a47575def70d821f6cdb28717907e612a43f1ec56832000251b5d77bdc3,
0x2e85ba34118c984898fc5b188a8432001ef4294eb28bf7f2cd309e4614d00004f116811f4006b90b,
0xa48980018a674fd3fd8d65e800b9a61a9b56a432875c375ddb0a473765e0704f86bd351f4ec708d0,
0x3f4ff719c375ddb78e4f095c15aaf63b2531a97059cc6791a6616cdb287ea1c980fa628d4a307411,
0x35000b99c670dd776c291cdd9781c178cf8261eb3b16a478ba94cdf428bf260005ba288f30b28c00,
0x5a86a479ef62cbaa8839656920c800876066d8e1001b01147dbadc8bb16aa1e011faca319e4b3585,
0x61cc680de46153fb36caaf4321f40047c3228cfd3fc98385c670dd70a5d96c04f1147d351c8bd98c,
0x3e10d2747375dc31361d989b659df426000385c670dd70a4bd765346c01b72213b4d6a5a6fb80404,
0x84ed106c19b3db06d9d9100cd100000119984ed36745480ed2b3c32af6cab358579071319fc3081a,
0x1f400841785ccf68057059c1d988d40009a1f6111f40063597a349d001b62f5d7875c32600026169,
0x385cc6aa07584f65c167988e10001bc461d4c613b4efb70dd70a5d913c45275c83507db22c90b2cd,
0x4cc2c26800391f40a1e44196226969844400113f6144000213b44d1b3d060016a3d97059e6239000,
0x4eaf0a01679211c0613b4efb268752deaea4d738f8693acf1474b31b6cdb2a33c5408914400013f,
0x6db06b9c7d000fd3fc984d07d6b9b0765df0a4cd75ddc4c5ac111c3136553858d65e8069c4084291,
0x83d7c59227718a13d108001b0765df335ac3d0b3002d685c30bfc401f5314b8774ec400018a28d34,
0x59dbe9666d95e74069e40d0093ea8c5fc1447c7a0007a2c6451e8000562883d0f001314b8b38a1d1,
0x4e4798c07a2f5c375c7c000f47a1c1759d877d6a1a4ee3cd8c1ce85bb1a61f2071a9b56bd351e915,
0x4205c6d8b34d051b620f1700043d34170b01f2ebc185c0020f8510e4a9690eebd894847508556cd9,
0x7c5c3fc984d0674c7112cc400001583e144392a5a625212d37522319dd9b49b0b3c37c440d19c00,
0x752230a82a001314b8b31dc670021586b0284d3c4c2bdaeb01686beaee176641274012000407421c,
0x1144f275c83516a8042180c2ab5a171f1600b1e513c00b213034c7c001d08701f4481584e25b4f0d,
0x894844e4d9b2e30b24879fc1c9f96a7a0bd70dd70ec003fc98260008a0773f4ff875c375c29765e0,
0xa457204c9aabcb70a8007421c07c2a850150a80013d342607d852194392ac343b7521788d8f74085,
0x48670edb06d8b3765df4d07c0a5d76b0513d0ef70c44134e16342ab5a170c02c7953c582035a610,
0x6fa5c1000042f083f4ff6b83b70dc075c29094b809e339c18329e531000081aaf63413a443b00040,
0x9884d0022c722025cd8f844f66f8a259e54110000a8408a21d3f4ff70dc075ddb2e178704f83b166,
0x54c9ab2cb77aec9100a528c4442e06135c375c2909f07939731000044cf92e043859e2905675c01d,
0x7421c07d12894840561484ed30f70db49d488c560dc40002d685c300b1e54f138582035a61035572,
0x1e50b8a4449fc1c9f96a7a1c375ddb2d9c13bc440019026f18722db07567998439f6707004400040,
0x254ae574eb1000070dd776cbd2d9c13c84f002d67401f448858948456e134e13936564c0e1475223,
0x1013411217870300b3067953c4e16080d69840d55c89a2ddeb42e2913cf944dc22e21675ddc92a42,
0x2de0344c73771d23111e84969840670001b1c89a0b0d944cc97f03c0f000b596474044000121f2bd,
0x85e1cbfc1b3461042debc0611160670004485e1cbfc3c42db6349eb1621119c9a58b018403c000d9,
0x1ae8540674bb2072bc09a3053003063fc3c84ed1b3c67b59d007d1249215868e87add487d210f000,
0x643143a2db6f9c225e571ad019d0752bde0a302180c0919c003fcf926f1425ce86f9c235cfb95c53,
0xc3472af5d485d8f742252108556cd94e47942e2914c670a8f47a1c17596a2b51c1e85b0f00026f18,
0x7ac65af6c8b2abf0ac53003031120f851d435872212bd56cd91e50b13e2914c000f20f852194392a,
0x6994619cb74d8499046a57db53eaa35b07a002037c467002d67401f14e134a91249215869d487d21,
0x42c4f8a47d001eb2de035807e0129c1f00084ed106c19b3d0b235eb842cdb2abd5c9a11851e65a83,
0x93c786747800206ab99d5cdfa14c004d03c14e17872ff0c3061e87db85628403c0007226abd3647c,
0x78d675c17398a5307487000712e8b780def1f98c1b691a1e3504da61306a0a9a914dc375ddb0a5c1,
0xa01c216cd021c006b878b69c375ddb0a4735e1d9781c13e1b03b1c221d8d67597a468016cd01e000,
0x463e114447821e1d818a51e00070dd776c291cde0704f87a5c0798d45cca56359d65cf60aa91,
0x11d790c6309fc1e000af42cb36c91e16080c6f2ddfc9044a3d8fb938a50edc3709d71ac733e06b,
0xbec87b36cab246b3fca52347fc38f81ac001cc7f9307f002031be419384a234001e0f83248b96087,
0x26c003fca523473325e24596a33cfb331ae7bc6d8cd82b36cab247f26000c38f823400842e126ad3,
0x76c4c0a4251cdd9705e97009b319e48d4453ec965a9e6114000f848a1c4e2ada61145a11400458cf,
0x6d5b31e0f03e1b17707312000116c8b2a06b35c375c781ccf811400af42c1f91fb36c98183270dd7,
0xb36caaf47c138001ad62c35698449ab4c0415203bec98114a5122c8b242cb344500032af6ca266cd,
0x4d60010531380010051115eb13a1021ee126ad3beecdb2abd1f045001625a49ab4c041c5e4bed85,
0x21ecdb2ac914451002288f0530004e819c63e48d715fc32451000a50a8ff3f5c66343ba44ba2de03,
0x404d00206718a13e48d779675c1c57f04307662138000b2cd79538b256080cd51384d819c613400,
0xb34d5138a50a8ff3f5c61998d0ee9115cba2de1104eae5ccca7f1fa9608822de43e028069d959a62,
0xf44879185b36caaf432296067188d1fc4800071191eb1204800210b849ab4ed2b3c51136c8b292b,
0x3244f23432002c8b242cb34480004514c4d58b0d5a61126ad30105480ed2b3c48b22c90b2cd11400,
0x2343200162c35691521180ed3012fb12032b2acd615e41c5eb8c90bc4c4c0c800af47c0c90b45a2c,
0xaf50b1f04e00040c18320c800b85628404d000d90ca1021ee1b4efbb36caaf47c42f138b11613cc9,
0x10c1d9884f002bd0b07c7950bc4d6080e2c2944f724f95cdc5b75fc6898f8441c1440021d10b36ca,
0x6db0b8257313c000908d86de41308b8d585476581ee881ac0042f138b0a513dc93e48d59d70715fc,
0x1203d4404ebb83d0004fc343d8443d00210146ca4aecd13deb15cb78469344413a458d0f86b71a2c,
0x139e5615e4bc90bc11ae7ad3a8c44f001103710b6d8d2c11eb399dc479d2314c42344e000d9b4acf,
0x598780006b4e9c61d2505ccca7f1e19606c175972208b79e833e00a59a459500614400c356984404,
0x29a38824237098c91cf123851001c61d25029973329fca5de19606c17597025e7a0c0a914069526d,
0x1fc0042db634b046b9eb3b23115cba2de1180e9304e91146c8af47c14400145e54e0780919a2d04c,
0x95c9600160026ca962cb18a6a2580044624bc9cf28ade709c57f1a2076479889375ddb598bc238eb,
0x258960022c860e2260003e48d10c7f8458f15c41a123225a0385a41188fb862de709c58fe8801d66,
0x718f9235c57f0621fc047958f61611792f2144002582c22d2b9a8431fe116f98f95e885987f00138,
0x145103704e21ce67710b6d8d2c11ae52deb80cec8c45774a11582c81e07b7f08d3243d000511dc98,
0xb07c53f0542cf9bc22c795c520dfc5a5608420320a111c1a20704e002d30f4a36503d0003d13e10,
0x1440047da56985a3c04f000b8859d77724a2b8953ac4e0004e4c4400c83c0c8000f52e1f472af4d9,
0x3d460168002d69a16878265206cc5a0011f695a6660ed1e0001451f695a63b6b46905a001444b4d8,
0x289de27a62579668026d6fa6a13a035800a932512f05aa4e830b8132645154a916d6f81418c5291a,
0x22e6a6fa5759a0063d85845e40705a0013810e5516a1163c5710688a12325980795c5a0001c6684c,
0x235c2715fc900c916b0d5a611011e5bc9e46145a00210074623ec5a011e563d85845e40705a0005a,
0x6ba068cd976091e7be9a16cbaa6632251d907a921f5a66a46a1fc002649c6d47d00077261c6284f9,
0x8caaf7d22f0e41321c6a6a6810441e7641e001b36053e21c007942c616c87912b1921b0a8fd718c5,
0x5cc9b002c869ee9a1c9b002af7d22f0e41321c6a6d5a94fa99b2184899a7994fc56896001e41c5eb,
0x11f078960b87cb22838199707800258ba7bd8c26c6a69887a0195258006a49b81a9968c137eaae,
0x8d41e0002a0781e0007c0bac8a0e0665c9b002bdb207d7ae06a4d1e1c59768c1363235a34c804496,
0x5849c001c63e48d715fc32496001116b81e3fcf92359a298c97f20c7141e001c6316332581e1904c,
0x8d4c8044a700280a698c28c00121a7b3a80631ef1d5d925235319fc308f81cc9575c9d002067320c,
0x6b997a3a92276971f8a329e992ac996d5b3c01035a1524b41e001a66a46a2ac0004c5babdef1c5a3,
0x8199a0a8ffa5c9d942ab2dc13abc9d0022b32871792580249d0005480c7f078962719a0a8ff3f4c5,
0xaae2f2740029def6309d80e862dda78be9627400276c869c7ea1c9d0005b1d4ba7662f6c2ab29c00,
0x114531681e841116b89d718963fde5191e46149d0009d7942c616c87906b190c50aa33609ef16cba,
0x59a6d13a03580a301a31095d724e4a6c04f145004804e0004f2ae5213c004a537b22c9b2c2c29c00,
0x78001919a130a2791de5781e841112981d6b89e13a3507800c356907804078001ade54e02310e62,
0x5d46b0012b4e02c13800718a1258ff3e48d709c57f24007a1163c5701288a115d5992b95c4101e32,
0x26cab14a9a26c0010ce3989663acb06e86b26d1f6cd815406b000f040dee37571768b000312509f9,
0xa5d60025e482828069d9bd86b3e16698810a449b2c5037b9715f944068006e9f95097562e0e2c400,
0x528da559a308db37ad26734b71418b242081400040dee5c4230000408d738acca7f0572e8b780e58,
0x2ada6a6413abcb7910ca9600979028765af4d6bc0d0ce0c43346031000501a9a6140002645154af8,
0x66813abc1a00206669970a8ff198c58cd830698f276970c603a58b78ac1a0016028c506d499aeabb,
0x3c4ae239dc904270cc004f1300b03100210c051184ed36b81e06ac80b1e55820381cb76aa2f826ab,
0x98966800c330635118001884a9624102450002c85820381daa200333edf05cc33001ae69e38a1852,
0xa04ab265006d5b13c03300027085dc780ae11aab04c5babd0a3ace0118000a9b03348d10e1692846,
0x63c57105eba12320ce06140f63ee966b997580098e2586b01d11aae04e91aac526c1d9a68291a1dc,
0x1f5eb47871631a38d68d320110780013831134451681e0cc0463e110687f80c54068005a61006a11,
0xa00527bcba8bdf40e487ad1a40d8fc5681e002970787e28c1e0001316eae7bd7368dfa0cc00a64ab,
0x5a1524b4460004869ecea00527bc75764948d4c67f0c23e073255d70cc000cc1eb22bd69c7c47e65,
0x3fcfd315ae65e3307a8ea4833a5c7e28c462ae9904c5babdef1c5a38d4c80441e000996d7006cd03,
0x3da96aac097901330eaf1fc0066a2fabeab04c6b0022f141e41c4680030d5a454846030109c6682a,
0xacda167c90001f4a10e2141e4308c343450000b71bdfc9606ba107f5cc50791f4308e230d0d1fc00,
0x1ac00b5a17bfc1a1fc68aaeae04c6800173189fc2419a8bc68c069784c571a0008445015cba05a13,
0x15c6b002c8b2448b2ece534411bc00826ab1a2c804c48abace2dc6f7f06ba12af1ec7e30e3590492,
0x686b0a9b0764291d4cd7708d325fc9607b30de422e358e44c844693c4eb37c6f81a966180953684,
0x534500009a5c9a167df61bc003d8fb861ae1ac9ab84311841936dfc5447bb2eca8cec960e061ac00,
0x962411bc1a1402a3fcfd1dc68242c8af4c565daec05601f2130cc33000e229a111407115de422186,
0x33258310684d2684a00033116d184ecfc061112206294fd6343ba44160cc001ad731884a7f1cc,
0x294ff3f5c375dae634295e1d9a459103c167adc0095768d473308f803c00818a53f58d0ee910583b,
0x952846f9761f0ba1c5ef1b5968d68b108ab0940f003070a5d7789c3140000a8ff93dc375c2909400,
0x29c531293110045b4613b3f015c9a106c19186117f048b36caaf43b03c505ccf63ee4e5c1676b87e,
0x1c1c9b644a000623ec327adb4725675c2620c8002ec58844a298967785c90c800134322682500134,
0x7588e91c0c8c6f9bd8b045ef8aa8dd3a909378200000488450000d90c872af42c1f1e553d6080c83,
0x2c0ea424de14000011e563e11615e4070220029304e911416059a003ae796158c089d97826d71020,
0x9e493696471845b2e895766910e418032818cda921c6a184003ac506a69d061d913e87a985218400,
0x5b8202366210c20003058b46e2c9a21de189aa3947d9a289c671409711c923443956620296692e51,
0x1811b6d527811af76598648cb3f820000617acba2de930b813a0eab65c5f281c671639710f477ade,
0x21c0c8cc0c002bd582031f0211ba391800008203a58b7bd5ebc142000160b2acb08051548d8528da,
0x85c480d9a28ade2ecaa7adc6025de1b88d0e443146559891f0296692c9325647a74ebbd8ab2c287,
0xfb416286d8200018f8441c7918503111416286d80c00060b22ca082cb6d876765e08a0778626a,
0x8b618719c5a2166b8c61001b61d9e08a077862e5086032edc6a216695ee3845bea10419aa3202460,
0x914ae8e8953c49114a33a180802000185eb2de9304eab719c5a2166b8c61002285b9947846800305,
0x1a06184457105eba12328b46e2ca18719c52368810d669566295d706f8079a80980e0709dd77700b,
0x3fd3a1d1d78cc8f244f802c008a218030001a2ab860136d1eba4cb702c00074225a40f0f40c08060,
0x3d8087f1c50300b0200029c530681a000201b1b46d9eb306091a00b15cba2de115a43f669e57be47,
0xa440979028766f6080b15182340d7e76820000516315208cf162c50811b108000011ef7e9a302c00,
0x807726020001b68b7107ade115cba2de1180d97a4ca6a0c133fda70ba991d1dca5db23b00b5a658,
0x1439718519d51f04281bd88ca898e0d88a57c10002281a1b60a00002173189fc081c6714f908000,
0x3b4f50d0001a9093a8de0f4000e68c1455bb211f29036001b61d9d91ddcfbc99a2ecaa7ac0cbce03,
0x710360f434af6c8b2abf0bc0a0011f694341e1982e4ed65434002519215e0f4000f5b54f9840d17f,
0xb21410d0004ad382142f002785997d95d1c6f8af9a1809f270029eba4c14028001baf380e390240a,
0x9f0090027502843165d77702f038dc91d1c708cc765e0710693b98c0d2bd56e852ac4f9195e02800,
0x715fc0141d02a030240900014bcdeb02800028d9160837ad1c0e46e2bc518e51f710a40dac802485,
0x60002155b5768c9b4070d0000262d024007ac14a4caf5011c404df038001def2031e4668a2b79c6,
0x900180011c4057d0d80016caf0d0a32ada6a06521a818695b598e563b566600a89b53e01e26a32b0,
0x28da6bb2dc08cf02f9ee149b198d5cad1355997b9e0f710c3a95418002c882c850f4004a4a170818,
0x1c6715fc3fc1d07027085e4771d87819a2882d7883616caf1d42f0f5291f64c7081881e406a434,
0x9486a694786d4ed4f9840d000779e2711e00a42d0011c4050437c27000140620966aaf7d0af0d818,
0x6203ab9c6715fc3fc1c7919a2882d0f5291f4a17084c47e40278342e4a301c855766d060002ada6,
0x1130383e144a9d488ed38940e09caf060094c52cbeed203456b2009000184c52cbeed20343706000,
0x7443128080000c44077719c57f12b0219a2341d1284309c00af56080c7c8b6f268818001d08701f,
0x6408d0744a10c180001809e2d7acb7a4c13a44086698d3feab7181800209719c5259fc3fc8d4ac08,
0x10e3391e7823c0800209020960b1e5020005a61003c254b018844577ae2d031101ddc6715fc13820,
0x3fc7771866314747722d7adb247a832e8b780da30b9a7af40b885d2505700fc20794227f0e44e86c,
0x2581e84033020000952c022101500b825c6258ff79464791850200065d9aa3877b640b0000865d9a,
0xb8119b88fc5318402c00a12af1fa0704eec02400026d685c30bfc4d0600463e11020a7115310685a,
0x19053586790c3319fc060003fcc58cd835358db4680b3ecdb2abd698092e8b71c41680de4ab91f,
0x6419a4b822001b66d00e038004c52c1003c0560f8512a43ad321225c36d2bedd488c0db20371580d,
0xc45c57f01c02a030880509c081d8102ecaa27dd97acd9a0439bd838a88050012e1c8832153909c00,
0x4b872af56a56c821e5b6c41b402800014284b959364828b9c609ce9409c478076014003d8fb03a18,
0x28004320f4a884896230140a0a1115cca673cff6d9b47adc61d1dc738146ca932b14041da301400,
0xac27000e5629b69dc10000db0540aaf55b196828b5cf8b9c6c28c03d1c42b5e07702903800b2143,
0x3034921303800752d7016134492a8561a0480e4b810c2827bb6182096a014007ac65af6c8b2abf,
0x790a6088d710a060b4a15b8e9444087157070897278aa90254a068d01c3e2e4068c47d6a5a623006,
0xa364c6a58c2048ca69a601c005995d98ca3698be6a681a745b01c00b48374a6cf0d42f05cd586c24,
0x715fc3fc1d07022288aa0b43d4a5c21324027807119eb05016a4e8d5018c01c0001d019e05b2f281,
0x3000444f602007030104a6060a99a01c00b22c969daa2155ba16cb631374102a16caaa0410001c6,
0x411ae2be3305db5ad550649a0606b405c001a9f96cc875b2b505c000402a4a410001945b9cc0b5c6,
0xa529956ca32ac99118516d69308d52501ba361a355806002c8af6c969db72155b47e83a16cb63137,
0x8ccff31407002138888489623b4d0c0180c444078bdcf5cc62299fc0501680cff1edc62719704017,
0x1c0c718a14f4f4014008199a172b3a64afae41480eb82ad73a25ed65c0c0030a44627819836b99a,
0x71dcab50037421c07c0d039d4b5c054d0064492a8561a04844054db02abd2155b53682b2c13b2529,
0x1c000aaafacc1303000b46cf122cdb2abd8196080ca5b928a050fd0258d01c004c5060180000402,
0x8199a090fd6b9833163303000844070294d5820381ecb052c9a12062000c06186790f6434c77f0c2,
0xb3c48b36caaf60658207668243f5ae65cc563692a2a338d6ec60c1104d76322af01c000294db2ec9,
0x8183b67ca5b90060a8243f5ae3158d8ce80025835d80b2e96a7e809001728400636c9601c63032d1,
0x4c4db0294db2ec98180b06186790f6434c77f0c202400090fd6b8c560e3302c00b46cf122cdb2abd,
0x29c5302c061144d4c49a0685a2581e0180084c3106c1901c060109666611024060021003c0b00009,
0x19a191e482585298e2794e6771b2ba9eb3ca8e7485f01c000040271dcab5003016d685c30bfd34,
0x3fcfd19874315d7771b47adb2478ec020ca7f06c174097944e4e83f8c6472448f9e007000dc74809,
0xa380d0004e03169840208b5eb29457846092980d000047958f845857906403000c449802c006d807,
0x2013039690100701c008429108173635e103800034dc399dc6caea7acec3c8572dc098440817ca6,
0x234f903043715fc5a610074200c8a501c0002db6034ff3f474315dc6d1eb6c8572dc09844eca4c4e,
0x1c005a560842030200b6d82602000718ff3e5c56f9fc95c7025e11b65a20700800007259c6138ff,
0x370e6771b2024f23147b7f08d324080004d0952c268074b872af4d90b07c53c0879510399dc6daea,
0x1605203a3960b21258142e65a9f02c000111e666116585805203a0cfd69c2eaf6caafc2b02400,
0x8d409002a9ab413030003fcfd3158d02e1118d9912e058d56080c55a6eac69ca9a0c47aa6ad04c0b,
0xb980b0012e09aedb99eb021360257202d90844636644b8156080c553ee9bab18d69ca9a0c0c17847,
0x2197097c0d00063669e48247022641034743e48628a5f0340075ddc24db23e0ec5bc8697c0d000a5,
0x7f2b39046c04c93ab4f823d5d8fc0e0000b0294d5820303611051ebb65b4baafd771e4225f01d0f9,
0x12d0a03239816352fdfc2446c3e15d39e3f030000294d5820381ecb05211b246312e978e63520021,
0x4240e002044c99e034005ca10034ff3f474315d7771b47adb23b00eb998d65e8ea4814844a918d99,
0x3fcfd1d1dc6d1eb6c91e65a8369c0e035a619d46a8c14841715b0fa03400af6ef0340d001b56e5b1,
0x771e41d089234f9325fc2185d97c040030f1262d7ae4147816161960294daf683b2cabb269903800,
0x4c52c1e80400096024db010e6021dc7aeea010004d80c011998440d03a1002c0a536bd58ed9baafd,
0xb5a170c2ff012e78a1314b0400f00300001009c772ad400c05b5a170c2ff0180784c3106c196d804,
0xdb601c284b98a595e1004000040271dca016d685c30010034c52cb600700001009c772ad400c05,
0x1009c772805b5a170c2ff01804
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 1067 61 0x40000000000bff80000000001bdf00000000000016041401800000401000010000000000000d10900000014c00004088100000040400401009091081910906462100432e5720208000200000000000000000200000000884040800004080000040080000000000000808488484084809302801397279000000000000000000000000000000400000000000000000000000044000010000004040404000040000118010808983080000000000000000000000000000000000200000020000000000000000008000000200000000020000082c8004000008c1451551432322277db702000200a40a790000020084c4478008a029b950000000084087100000000008000800008b2e2830388e02aa044400000000022222226441040041042aaaaaae8808a28a2823bbfbbfb9808828e3823b3fb3fb9802440208000008a30a28028e38c20ecaceeeaee888c8888818100124810d0821455881800077555756777500000000000000000800000800000000800000000000200000000000000000000000000000000000000000000000000000000020a00830008020c28c28ff83b333011333133331323a3a32000023ba220001111111010109b0b08089111911050739333113333b200333b3028323332002333200015ddd5cd7ffff3c4c03c87e3b
      ((0, Nat.shiftLeft 1 133) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_5 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1581345, 5, 25, 50, 70), [])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_6_0 : List Nat := [
0xa400067d0d6759675291001b1a40ec6b1a471290001ae78290a4000a2289a240070e8a591a588e90,
0x78a3c032940010a435807641a75c6a2ba0e1ea1b88164a4c004e28da45fea428ba329200289a2a90,
0xa599f7de93a5c006fe025f601a4c5174dd960124a5564239e279e3c032960010b79999a540059091,
0x6c5ae6b0eca64006fe026017d805240308e8f2990010a43563781ae6fd86601d2a6000a269070e8a,
0x1bf795636b9e0a6800a4a97a2e8ca3a8fa46981c85172dd376695a65646a1bba5c00781e279e99,
0x1edc2a7400a6a9b749d961c1a145d74910aa606a2b963a3e0e86e8e1ea8ca228aa7000605804929b,
0xa1cb2ea38079e1a7e7d55d5c5595b5a51527000a79745bcf9599314d0d7a7c00549425b69e0006f,
0xa6dd27657d7f1876181a755d73c9021aa0ea74f64ac9c8f00a949ab1020b76199651609d610111c8,
0x8387a270006c6a03d9821389075dec7b849749874097e8063c032a1001ac691c4a80006fe0281d82,
0x995078e46527000a728ba268a2705176581a6d246fde5a849c0010a4352aa85bf271e0a6c673061b,
0x88267202c0025e9195c568f9918002719f4290d675d475d871381a76502a6c8d5fa017dc196c5ae,
0x31640b2540b0000dc4274c3700160a7d5791999651d37681a0ddd5162261702c84e388406507e62,
0x1400088267202200188619d6194007b1ee8982c0b0006058774842000f2409a75f9857f2017600b,
0x6b9a5781e3195ec7b82c030722d9c572dd575e549087f1706a2b8ac83c228766207e0d0200601663,
0xa5d8327138a36917f9b110902439245f985804370169aa3065a268a3daa001400a2e89a2aa03b0f6,
0xa268a7baa0030f68f090020004e1fe62cd06c5ec7ba8b03289a2a54a8171371d8899a7020005314f,
0xb138a44d04c8080018a33d32a2d9fa268a435f7a819d75db13d84e0b0000218a33de57b1bfa2db1,
0xa557d5c601591e279d020308e8f263001f7a4e4600138a48d04ca4200183108f24090e5fa010dc08,
0xa25c3a29766962098c00a1c0598d354eccf014000224233d32a2e89a428a70e4667c5174dd96fe02,
0x8f06f0281694a296ac40226058419456000a027d5ad695a92c8015c56d2f4bc00561575592c4b000,
0xa2d32a428970e8a5a1e178a465919f1c85172dd96fe02089826017d5c4ac806653c4fe2549818dc8,
0x5600056183109055fa010be424e0cf629357b02c0b0003418b4c9eca4642001584ee425600033d35,
0x7641a75d9d1aa0e8469d3d92b6b0988f00a949ab1020b84194908007b19f435f7675d76c6a0138f6,
0x621d53d0b6a7000428ec1c9cb6b2970024258d0a67c51765e560182496420028ba268a5618249580,
0x8a5ab1008982e10652a100183109053c97e804890bde290938a45fe6c69758e8b7b289a2aa03d865,
0xa29c391968785e267c72145cb7655859202089806097d2b201994f1254637206f0612b8f00a05a52,
0x42872144ac72dd908980994f118dc81bc184ae3c0b80a05a3b8a5ab1008982e10652290028ba2690,
0xa69f767c05001828a59f43580675d975c1a8a4006c69758dae782a2002025f55f804950bde178963,
0x72c770a1c8a228a668a7a31e8a3a8f6105a9882c0012fa1a874cd3c4fc050b14c53e9ca4aa1a8a29,
0x3d86f1f9c2a84001ddc171063a48007861c328f62f0777122900167785e23286c58cec870fd2f1c4,
0x12c1a75e291a80b83a9d3da524aea02200c6ac4082e10652a3002908117d8044b8a6220bea300292,
0x669c1a940060aa1a8d9fa90f46399a706a300180675d975c1aa9000a8d83109053c9255fa01601d9,
0x5a2a80019fa94f43bd9d75c4e069d9a84f6234ca249e18f2a670e245a2a7001831097e416a60018e,
0x5d16f5e0f9aac009f55c55d6956d56455150001c27a62aa8001a8ae83e201eaa9002a13d8ca78624,
0x6663019e208b42583eaba795cab1704b9302c9511e590792565fd90000f9401621e64b5019cab000,
0x2d641900008764190000180d22d7a4676663079000a069ea09745e0df424df00046aaa10101e9,
0x8dc67019c28820d0944083ced3f9e90b590ab1975c2664c074431222e0295467f0a4005695946a56,
0x785e23286c31d647b9e8870901f2a93d072145c572dd3764a537e7d571155a67e56e06aade495a35,
0x8346f1010f1d0001d06c891f3019c2664187e20d69c1287c12002227e806709a70621f834121d000,
0x1d0f444049749d965c8b4087400072145c574e956656479df81d1ab2050f1d00088a241b0b8001c2,
0x8e812001d2765974090e22d220012243c740d0740006f1f9c21f800701f3798ca591e743dab48800,
0x7f6010a5682e07e7b9e81d012489c07d5ab04800124f41c851715d337e7da555c4556956d6495812,
0x6ac290006a1260e8469d2f1e37a0671ea1d0a40070e9004a922e1687861c1b012002a813894755d7,
0x12ea1496290bc293d9b125e9d31a048f20e234493be652b012002a0222040a6659f0a77206f7b92b,
0x9f1a787c297f9b13d8ec2d9633d226618670019f658f40a4000b28ba268aa8ea70498310aa680494,
0x982894561737c740019d1a9fe6b9e078d631b0c716a1a981644569e5d1783e51c5c074001d475c19,
0xa95fe5440019c746c5fe67d9d3d07f000f63b0743d19f1c8b6715d57f87f171ae781e358c6c16a8b,
0x788ca1b05a3d8ec87262980c758c7c4568ba2617a79745e0f9425702ad4b1fc004387f0dc7f002a0,
0x7f99f0a5d43d19d0480060c42a99fc805053c9851fc7f0016758de279000a2e8c640005447f0bde1,
0x17458942998005e9c660ea68042f784ca1b0f6870c71f2171fc00530124e28d64289a29511fe90,
0x9811599896761d1869ab665d30961906a1a001715da540d2a35e1425156d2591f258003e51c5c2a3,
0x60c42a998b7f201414f24383719ea87f9b13d8ec86a1a0019f674f4aa0007f9ee6b9e078c6c168c7,
0x1fa2460c42a9a01414943c60431a9d5c6161f8004e28d34190a268a5447f86a907f829aa1d41fc00,
0x1faa0a48b860c42a9a01414f2250da8107e0007e3d8ec25201a99c35da953ed0b74c8b1f8006c4ca,
0x5aa005a52c1f800a1a874cd3c4fc121f9324f8d0048001fc2ca2e89a2aa71f97a3820171aa61f800,
0x3b289a2aa02f1c47f98e1fc0053d354eccf048000147ea18124cd3c53d354eccf01400a027d5756b,
0x80d2c0017a379c685dd11f21c8742f804b075d7e679052e0000a6a875029000cf59de47868d32990,
0x2b4960012c5f9fc805159994f439a074571580969409600181679d9744525d90b53c00414fb679a8,
0x34d514e0297f9b13b0f66b9a5781e331c5a1b2602e09671a235d89600183259d79941a765814090e,
0x6a1d176181679d975c1a1d0003ed0b5f9fc148ad76665604741d00071a23590b80007fa2d32a268a,
0xa268a1d13259de4784ca3b2a02f1c47f98e1d000544297f9b13b0f66b9a5781e331c6c2e1831d164,
0x149d376596601d69922c0805505a138e42457400751d76581a76581409255fa012514f00138a3590,
0x6a14f0018ea212c719647990b6812c0018353d2c5fa012515d6059e7645242d646a1be4b00043925,
0x7212c7a182612646195d60d25605d90685275d0b679646a1be4b00053da066dcc42d6457400701e6,
0x43925149d96016b00181679d96f8526ade742da85a8004c93e59de4785e23285a3b0fd2f1c472c28,
0x1e83b0fd6097d8052b2204b5ad81108b45a9d972149148a76110b98964789e727c110321086800,
0x2b5d92504b994494961a001817641a149d742e1a6796a591e079dae6ae0b5a8004ad08252015fa23,
0x421602a0455f9fc805152504b25c0ba7a4e842ab7a8ef6109f9889f002235a96a001024397e80452,
0x7654906852145d742d9e27c29669c81bcb488c9f0016a1bdb13285e721e182e4859da879dab73cf7,
0xa40001bcca721f3575e76819b7e0f76ae80002a5669c8a228a0a1cba2cbc785678900060e1a60442,
0xaa2aa002804ad82139d7a9df5892a8a00006819e43aa7002906814f701e76ae900010b7e1a86ade7,
0xa228a1ca8b485e427c001d12c27e90a004f75ea753db87cde679ccaaa9f5609075f601a507400224,
0x785e23286c5921c7a5f14b292a228aa2de43f5e85f680000ec3d9e46b9827ba0b6ad2c000bca49cb,
0x9ad546a6560007958940ab4006ac347ecdf1467d74d5c4556956ca5959498e84001a0d100006e168,
0x1d3764493d0df2967d571155256956e0697ca495aab8e806896ac5c12e4c0b2ab509468a15c961,
0x3f96011e561441b49c7a894068deaea069e99a825e0f9425702011f958009f55c5696956d5946aae,
0x3d59b705c863c281bc25715cb71968785e21b0bc5921c3b0f68c1e4241ae608c7a2deea287c83c40,
0x551a90b4001441b49c7a894068deaea069e99a825e0f9425702011f200002544f7f601756806819e,
0x60f437ca59f55c456ae5256956e0697e3a652ab01a108941fab1704b9302caad4251a285725866b,
0x790906819e66dc17228b7b98f0a025715cba29c65a1e17886c2f0c75921c8c07c6ba0f201d376449,
0x139fd805d57ba806819e3d59b7202871630101ae100003dd084ac946084e7f601755e87d4870b447,
0x403f4ec7a1825f60112c2f7861c27c527644a12525200007928ba268a719687846c8722925182,
0x37c0059d68a2dc6a24b20002d200a1a01a0678f566dc163dc65a1647882d002010bc9878a3c0b8a1,
0x201a027cec3d84075c4e10000a01f18052c250952f1cb41c800a1c8994a720000285646a2806f1a0,
0xa268aa48ec0a5fe6b9a52e02d000801002d75c4f1392b0b4009582d0b400892aa75cf613880000df,
0x8f00a8ee386ac27755d7081d367852814f02a0df0028d64289a2aa0639fe100001b21c0b538a3590,
0x84c2047c003c12166c45185da7c596091258444a468006097d612019904c255869892b4942328498,
0x851f0d0938ed250c0170023c8408647c0047d21185d3228998051a2551a001a0149d37c42109212,
0xb5324f9e4168fd3b15f2f1c472c287204037e2c7a18e64e88719644811a751d76584f0681774dd9,
0x80596261258404a0761120000751d7069d9605055fa012502f78525329962013e0b4002c9e1788ca,
0x14880591a82bdd80b4004848026480001d3764216041647d05262015f893000f048445185d37688a,
0x2857e4159e815a86ade7200000b6aa4c93e59de4785e2168ca88cfd3b15f2f19372c28720df8b093,
0x7545c48604aacb24565f910552c80050952599b333a0a4de6e654b200223420ca7857e8042f24c00,
0x6ad21791ee6097d41cce001b1329e159c2f5a1fd80532a997e525051299e749d9815d10685205451,
0x2f1cb57c28720df2000033a012502f131e13da1c27c52765811252527c005f9051299e7660514851,
0x75c1a765814157e804940bc98785258f0ca6008d7a02d000802c89f4c93e59de4785e2168fd3b1e8,
0x785e287229994ca1687c31ca87066085c40454ec7929e999783e5095c0ab5393d350800002d24c80,
0x27c005f9fc805150be668707c85e9e5e0f95c14e35cd44f49f001d7069d9604f24157e7f2010bc4c,
0x3b0bc101c405c007f9b1a80ec3d9e46b9e078cc74c85a1b26027d084144a679d98141a755ab621ee,
0x10a3b192728400b4001fa86a1d364f0122587405d830b538a3590a268a2009faa93259de4784ca,
0xbe0120d7e4209600065621d5434b620000a453258d0a0b592714cc0b400789e70be0120d7e42074,
0x27c007b1ee20cb20012b421825fa017b02f27c004e28d64289a282d7f9b1a80ec3d9634c8807b1ee,
0x609073d9845f601a80a10bc4c261e18f00a949ab82da03c08966dc80a1cb14e1007e64989862b10d,
0x2a1ac72e622f81e8e09f00186601d22c800a714927e9aa6182145d9605804949f0028ba268a27cb2,
0xa60fa3b1826117d57e014aca10bc4c261e18f00a8edab2c925605d906852755d73c0b4679c88160b,
0x72c6314c004c93ea605e2c8cc72cf14967b14d817659e1489b82e106a0893c0530009f4c93e58e9a,
0x5e26e3c8402e224f02d800a469c5249f0009f6c5bf809825f60113053a706f721492c90d3c4cc,
0x6582f131e13c52564d81678b64aca1260b4720f08f08902a108ec1f075ab846056b0a87e66261053,
0x58d0a4759874da85901a75dbea9c9f000742585327d324f9633e90a57d9874dda068522648a75e01,
0x6b8ce0019874c520d90e87c420267684011350002ca9b5add943442148366627687c110261033800,
0x421056ad8176603069d7a9cce0012b3d8346ad9333a015f90580d81766a775c1a0d000338d4429f7,
0x1827dd98265d34b0004f9492711a002914c89f781e279c343397e8040c8f09042998265d30d000,
0xd1326c45e27de279cce0cd7e8052c4b8524a998211da87d96024f1841930d00074dd96629b7dd2e,
0xa9c9914532a68362c8f14048a8045e591a86f884001e279e1f0300969838832106ac3f4ac5e00291,
0xa7dcf6f9ab4680046834211d9a6d81a69ec6fde5415246c57e8048d7b80c8f0340001a149d74a90b,
0x10a435ae195f74b8007f9b1a80ec3d9ae781634c8807b1ee3397e7f2010323c9502e42da097915,
0xa0a83a156c5b5525500066192769ca658403c54e0012e6619274dda7141a755961710157cbe8e130,
0x4c8ce5f9fc8040b4c14e4290d4a9ae65991305d2759da6818185954456699202272e130803400281,
0x129f3408ad56c229de696111597d5c001cb84c2056c0060c530d138a3590a268a46a910b5e0789e7,
0xa3590a268a7182d781e25a15457198539d34c01a7543c570004290d4a9ae658c1749d4759da681f7,
0x7e2a76a1e76e21fa51a73dda90010a43563780b26b9f7654005c90a4b9e058d8e00099661d35c800,
0x255e1789252d84a6792b2d0a1261c83c23c1140a8423b0741f6ae11815ac2a1f99898428400a410b,
0x82db16b1cb2f8df8e01e2d800a45325718e6559874dda068520d9d7658f14059357c8a805a90bc4c,
0xbc4c255e1789252d81a74dd9185cb129ac9967b2b0b6001d575d9e6e1647a4b4261c88f00a8edab,
0xb6a2d32a2472145cb765c65a1e17b0222c9015f4ac806652544a494b60029a2c8f14055f5f601,
0x780b837c004352a2c9a07d0b6000a5436982ca8b7b2895a1c6294002d982265d3a68a575532138a5,
0x58dc86811d0a1ce5915d0028b4ca89a2851764df2c9014917d2b201129d799419570006fde56b9a5,
0x780b821000294b65729a2c9014917d8055d789e70323c6a48e245d921084001e642da06a40053d5d,
0x18ca5001a9590a14352a601d9148a100072145cb766992840028484a35fe641b1a268aa80ec6b9a5,
0x2b1cb7657d80422256654944a28400601d90685275cf01aa0ea75073d97d804952252b90a112d1c8,
0x4e28fa3990a268a718a167ea5436a875ea4139f73d9b10d00037d8228568785e2590a5435011c851,
0x789e74c96e719831d0ce5fa0102d305390a43591658c174a16604a1000d333d32210000d0844f949,
0xa80ec3d9ae695e02e16360d32258807b1ee3397e8040c8f2540b97142da073dbe6ac05002910b5e0,
0x6c6a03b1ae58de0048000040200db76e9bd014174be86a1d364f0120d0844e28d64289a28a17f9b1,
0x66dc86f02872dad05c00a41a96e5af681bc0b80060c743397e8040b4c14e43591659d28518105c00,
0x1665b1284594a2ac34002019c44706a790b8006416ea268a049fe0b5e0789e705c2e20dc96e5a0,
0x39d96305d2751d6769eb1295b680f56b464721bc1c0fe5c42e132779a4477f1150d1434c5343602e,
0x415b267a052d0002540b25896001bc861b2689b92940036971730a10010593d9e258004290d4b9ae,
0x7acf0688a5001761a0c52d8f5395cb0a0cc2f9c88b2382a984042622e000128c29be136b0b600108,
0x731ad338005c4b8190f03d576128ec9bdb12e000720703f9761a2282e00064ca129496804152d0b8,
0x72cb825800781e20b99874dda06852755d76590157ca53c5881703c8e0be72cce5c4b82582e001bc,
0x1b4433f8b684e1c3d41d0199b842410c896001434c534360b8000e56b0f59bc4a294003c4ec620cc,
0x10cf58419b0c9ef10c0025993295cb0a0cc2f9c272233454b85b1625294546d1e14166784ee32cc8,
0x32cc81b4fe24635ab8b85b16252945140ee10cf13b1886c5f910c0064ca572e130a0cc7206b0751e,
0x2e58cfa4295f661d37681a149d575d9610dbc730ce72db20a1c86e59b0b8005c4b4255fd259e3,
0x721d38cd152e16c52945140436ba57244f03f99b32de17ad665890910c00781e358cc895e3802843,
0x78dae10c0010c65619d23d907128a16127310c004350157d712d09513dfd755883c4a572c28184be,
0xb9fea69b16d8431cdcb6b0ec6b9637802e001bc10dd475d8613c1a74d0d4046172d716b1083b0cb,
0x222e9f98e18407a62258003b0f1331cb620228a865001a0149d3701b66bde07f9636610a10c00,
0x755d765aa71286b2bded7bdb99bd7102c0c2d0918f0151949672e1184c28331c80501e8b2626102e,
0x76596069d7435012d19836971860430002e6a443439f86c9b66bde078dfe58cfa4295f661d37681a,
0x7fa9a6c5886310710c0064c4310c00438f5414e572d7e36a010a1c83e84c2a163782776b865001d2,
0x6f9713e963781ae7fa77660194ba791940010c521cdd972d81394f210c00195817641a755d72d043,
0x659d4769ae39cb46610b5f9fc8044c9de69454b80d034001a01487374dd972d813c9056b57e2b601,
0x163781ae39d0b2599874c1a75cb45f98c805f9130960010d7dd967518c2d096000fa40563781e2,
0x4e4d9a353205c2e60c43194347f9b13b1636b9e005c000d096428ec660cc3a9cb420f76b57177434,
0x2e16c52945548d2194009f51555d6955a4a56959444430016c5996246c34001636b9e00b8003593f,
0x6c828721e966c65001685910b2940060c53468960013204a88a2a8c0b8fa428ec57dac72cbe8cc43,
0xa1c866c830010b7e1af2d8007f9b1196a2a5d446b9e064289a2aa03d8807b096295cc339bc72da8,
0x8d95f40668659da055989c4e7000b85b14a51552348e5001cc6f19b6c9b937c005a083730ce72db9,
0x2d2a75f9fc8211520c002d883394e72544c9a515ab9fc8d95f40668659d411cb411c007f601456ae,
0x4392a6495410998854e7000e720c4c9a515ab9fc8d97e57cb475101658e70010e42d81765af069d7,
0x3ddad72e110a1c811483000836bce56f99055289a28830002e58de0789e711d8339ce564074a268a,
0x424005cd6155509001795d51b3a800781e38e41e02a3827c004390ba9d811ac837809f39515821b2,
0x224cb261e18400b0463b468006bc688a9884952b108cb785dd0d1095e5753e516001093e17759555,
0x5b0750007940c7523cc33ce4963475000f9445665cd505567f594783fd30001795d4f94b8003c120,
0x7209f469af1a116789e78aa1b02c0c045888e23c84125238451099e1ae0e862678252e4c07554153,
0x48d531e483001832d17e7f20120c53130e59f51555d699f9569a6606c4123b28864dac711cb0a0be,
0xa0be0362c8ce3862157558c54952e1286b8393020d509fc8f3e0ff1e078001775955523c005b166,
0xf0001a0788a9884accb7843442478001fc8cc151565f20c00789e786c476c4123b288699ac72e1f,
0x11c003967d455577f5699f9562544c982696c4ec64dac72d1a0a0be720df4b87878ccb0792b8e03c,
0x821695584a1adb21e0f724635569594443c001ad72e110a1c81147800190a268a0482d781e279c47,
0x7f9b16b0ec11c00196914c8e73e90a57d9874dda069d575d961d48311ce50f27d455574390b2daa7,
0x2544c2d0f29a4ad2ed159de3357c8f0010219483001b26bdad3b475001c08217e7f1151940042998,
0x6c5aea81e32f4cb43c9f001fe6602d78a710bc9f001440b963781fea45983950d9c5967504a1d483,
0x1487374dd972c4723d90a268a27c2d781ae1d5fe70203a4583195326f9540b40053c2d2582d0009f,
0x3c9244380c0de5419c6a0f1d8a7c834559974e6a069d50885c84c47001ad69dcb898720f0000f1a0,
0x781e3201ec7b8475a29c70c120004770d4f590a5665d376a20069d765cae490470018310aa67f201,
0x84c723d0581a9d405c004be86a1d384ec1751e8d0b5334fd4c64291a268a7f9516c412a5cf66b9a5,
0xa282d4c817358d94fc1700167791e1328ec100bc7102d001510a5fe6c4ec3d9ae78cc732d0f2f5cb,
0x3f660870bc72c28709c8018473959a29de89898405c00456ae8e847000d93a5e14c9671000064289,
0x19c007f9e86d9f860d8c605d92d1d7068580013951cd610000a34174cc4051167791e13285a1b4ec,
0x791e1328ec3f4bc72c730a10e42c5819ded7e1a2a9dd76c84f3dc5800183605d9069d72bcb48b18c,
0x60d81109d9069d575c6b84d5b172764adb2170007b5f866ea775db213cf719c003593f365321fd67,
0x765cb604f26b4bb762395800a8e080001a8591be1fc0051167791e13285a3b0bc72c730a1c843867,
0x6b9e078cc71b08053da9681a87e08000183201d79941a765814090e2b480002a72d17e1fd0b14873,
0x72d861c8f42580070dfa591b242e2043c372c1d50f18823c00171900b689a2932544297f9b13b0f6,
0x3b0f66b9a5781e31686c9808f60c42a99fc3c902439156143799a64259d85929ea8d78048006b43c,
0x1f81700001008036ddba6f4050487ea1a874e13b1028d05c58201334fd4c6402da268a544297f9b1,
0x42cb6781a810000269d36669553de06bc2d001f8701fa665d37684b8059722d020a4000040200d2f,
0x6c9ad72e23189d331a9d069d7838491f8000a5b21002d3dd086b5cb189d322e0112c9488aa116000,
0x12c944962902c7e7626a9f160456aa1246a7664e8ee0e1469f0329d3be232205f335cb840541f800,
0x72e1f0a072189d36a10a4341a75e2d2b88f00183270800002ca2e89a285860c42a99fc804f24090e,
0x4290d674491a8ae83896a2d906568ea3c7e00289a2a961e9ae7822059096001b2100370b4f76b5a7,
0x938800005823dc37e1c0665d30685175d0a436462ba63160005307e2008f7e1bb7019974c1a145d7,
0x4fa8ba268a1618310aa60218a804f24090e2504b0de2902c800f1b6890da81008001d89f171582aa,
0x6c9ad72e230a0bf189c874c9706851755d78f2193bd9d029608e23b079aa98a0429c3c0007e358cf,
0xf1d89aa7c5811567449749d955051a228a3bd902228ea3cb27a09728e3c8400a6523b82daa16000,
0x75d0a6744974963789e787c0c0e4098f2102405f0452b28daa9d60b66439001e42516712de178925,
0xa99fc804f24090e61437161241f9ad69dcb87c6274d631450a160000e5d9125d79f0191f80006851,
0x7681a2685175d97434493c922804390dc006c8400b4f70ddad69dcb87c6274d631450a2000060c42,
0x3dd084829574dda651ad72c8b804970685175c288f0ef8b48805a118401d02000201f870037665d3,
0xa5cb1cd0b6a1af7802d001ad1d5e03b5a80a4004fc084d4cf530580dde459c29789b21002d6a14f,
0xe4000dda0149d9701836061a0dc004390b7e183605d9069d7a9c7f789674d6aa5aa0b6c437001b2,
0x765cb70203089836057e2b6016f8f299494580647216b1c01888e3c028168ee286a83f2220b84193,
0xfe0b8419664cf10e4000dd324f9e459de1788394390b7e16460d81765be069d7a9c37001a014873,
0x100004a90e42df860d81749d9068990d9d7a9cb41fde279d7e8061f030090e4f61783835038001aa,
0x125d799419160004c93e0e1a0149d3765c080e9b6057e8052410163235e279e3c030380010a79598,
0x87e640241103e100dc00020840b4370e0584a90e7e051765810200068052765c080d815f8ad80524,
0x5b13138ce13b81c001525214d35480001745d5521fc0017c11422646145e000440261e0e000104a2,
0x1c8f17da69f208a6a4547f2016c5bd343e4fc3241c00090058f10e21003c1c8786391d151fc80,
0x70009ea780647f0026497c1c10de56097d3c63c058388400f878632016c4c4e3344e1518ee5d41c,
0x6166497c1c4d68b1c9c5a268a2040fa7dae4560703c007a8ec5f4638f0160e21e8400f03c000dc1c,
0x3c001250d404512b1dc9c9711fc160012a5305167c497727240564781e279cac3080c56c5e8347f,
0xa1c80501e98838001d86ed89070004c93e340160010e42df865dd2751d676989a9c0f059324f8d0,
0x124ae6760ea76709320241e5002dae98de32400c625858f0f205438088bb98a380785e001cb84613,
0x2ee388cc81a81ae78cf60881e242628f0152040081e024569f204000596e5c535a2cfa4046aa268a,
0x17ccd72e825bcf93f063089c88741b1f60d0e00002e3b0308172e133352b240c478e3c0e0150e000,
0x4d0d71e8004d68b1aa89a2a0ea747a86d6488189614f20e1e15623f931825f5fc454f64ae81a7a66,
0x618805bd745b0fc4c534344e26c26c1f800656a2a6a078097d7f1151e9525216d355341f4005b131,
0x8401d214002ee338e07e0548196df25f4810001e08a627e985204001fa3c214904adaa81df780915,
0x6c26c03c00809076a881000f26508172c282fdc88ce381f815214147e9859881e96df25f47e00211,
0xe163789e702c0c1f47e6245d7ea382fdcb089f291d86608815f5fc454805bd745b0fc4c534344e2,
0x779971f800682a77510e65c5e0000f6819974dda069d575d974081c5805e53124144496750a9c0ae,
0x99c80980012c947e9256249a001bb23d974381c7559974c1a25800759da6259977ddc0688f001d4,
0x2016f5b1784c500388a5001cb214cd25d2028c002692580430056389881e27c002fcbb72c9c000a9,
0x3c994272334549f1259d9c094220a32f0a525cb37221007e62054a78f204029aa8ec9f000fd7a186,
0x8a4491a98902e0e3ca3ba75940312b3d85f2221017c00791675b9e17894c590513bc267ea6a61589,
0x2697b2940017dfd8041528d158ce5f1585f0029e2696d4c53435ca30014b518d12680012c94269fa,
0xa285f5c63d1204b252299380b120007f670454493d292295425b54b518501210c599e18702612000,
0x7f2011fc4b9a915295425b56652d174a4ab1400065d0243960665d3069d575c9f4d532a2eaa14689,
0x119fd80672456ae068158da7a5800f0004b2526a41115ab9fc8d84658278118005d9ea609045c57d,
0x13528c48001646bde0118007fc0f17896121d2751d67699942df8591e2625674d532aa849140a3,
0x608307c23b8e03307a109883f614808ad785b2a34c53419866002439603302a3b17c0061d9753c50,
0x5494d5b4eba1531a1069430f31d826001785b16fa8d34400c0258007c25a5f47f0003d176380f400,
0x45681121e459d54785e2480ef098ca66844870061405f650660f525126111fc248ad859881e97096,
0x682774e131890e42cc2781a819800756196245f0004642cfb3b4622fdd37696006851055d575e33,
0x789203bc50110a98702625097494492159490e590180a9823807850001fd80426098007345f17c00,
0x980850500d0006920152534b25c0eb7c928324fc418c31d8002696c4c534344d54dc69001e459de1,
0x609bf6d8480e1fd4540e0016e530511410a43563781e71259d87c7d0340e8e076455fd91e5e07994,
0x78cef310380002612c944aea188987494491a87b838260010a434ae1259d1aa2d8460e61c44a74f6,
0x609fd80515054a55096d0e0f42a692872225998547262589e0041ea8e0c4020001246a84613110c7,
0x709c8199d575c5f1190b3eced188bf74dda581a78cc3d035354ca8b1ca89a280eaa8265c5b681094,
0x40008cc5608e5f03c008726001847038004d4a31b21c9800611c0d000084e40f6c8290b5c472c28,
0xd58c69481523296d5c179535314024b35471671d74dc1a135d94197f6c1f603400039157f44b,
0x2799776a100842d00049749d9214516509e485e922c3c0980075e650682774c231892167cac97015,
0x902d0004b25097254890542d12426749d921451651210e48b8ee3c02826001043c52529c42989e9,
0x98000b43c0b4000cc3f8403d001043c57d669f009213320277552556dda65c3c00049674b2845f0,
0x1635502c48288a2990a3a8f09a015f8877a62d6503d8ec300c42d751d765c1a74dd94942124a10,
0xa4e3fa7115120260017a0400d09935a2c723286ca268a4821c8a4771f094138c7805d73d2a95f80d
]

private def ch_6_1 : List Nat := [
0x494a210a647a59709800548805b5705e4a24c50092e62671d70642c000724290d58e8ba268a562a4,
0x93289a2aa45600d000264d563428fa1459f2b1d37644379554601825f601a228a6402c1a68e2568f,
0x125d906829001b20a42600168785e232c5b590fe3b5602f5c472c28709c803c0d0996e5c535a2d01,
0x36e133d8c60b0006ec29109837602d001b26d82672c281c85f7dc1a765800b0007fc8f65c7e071d5,
0x23ddb65c3c0005f3b41a74daf770620f000a98e0804310002d6c8260b1cb3a5e30a1af17ced13827,
0x110003a5e178d67a2e8970c310f1cb099ff23d97071db7559974c1a0f0000a0723d0db0f1b2335ff,
0x6c8266d1cb6fc287358c3f9af6a1e00f0000b03c434511c9d372c266ec44109837602c001dc7fd99,
0xf167785e232c467545f0a1cb099bb77d890f0000684e74cf1110db6a0ed11800435011459f74c44,
0x118486fdf767c2c001e459cdb785e23bc5b6a19f040fe8100f57c480006953548180d515d2611800,
0x3e62455fd0642d0002c4d4cf3403c0b5b2099b472c287085f0684e09dd37661318849601d4164f5,
0x7ca628e0197f5151a54d548e6354e86d6740f00067de57c963781e716e1f6bc81104fe57cac11985,
0x1c8c67dcf6a89a4a2e88a283c001350b50a7dd63781e279daf0edaa3f8f64ad076159a29c8257e5f,
0x3b16de10ec003d52569d8975a120b4a05f5fc80419982624549d1182d00049601d461cf569c3c,
0x74c440a4006c826711cd17c1a1382774dd984c620843c410f1434ac1c9350b58775a64625854202d,
0x4f5379d0715f1f604000410f129ca99883c001af6a1e00b4000a42672c280b5c80a4006ec2943451,
0xf049040c63d90729ca9988100013579167784154801980492741948401397c101a54d548d53a1b5,
0x41bb7fc8f61ddb071d5665d306810001b2099cb0a1c2721cd17c1a1382774dd984c210b4fe3b585,
0x982d72ced0a1cd17ea6109838041a139d3765cf4ac8949421650928400d001bb109837601300029,
0x76c4204c006c8260b5cb3f8ed0a1c82a0aa66e627a585040004fc3b0354c0580d0000d0b01004db2,
0x68013001e1788cb1b41372cbd3dced60d6472413000730a1c804d643f8ed2a19b989e961413000df,
0x40137fda005568785e232d643b4bd66dcb7202804000771db069d767815000135a02f806a6011bc,
0x580004c53a453558d2179451765806084a494130009388c974d63c58c0a4863b67daa82c130003b,
0x7029250978f00a8edaa0e5da82d9804c00059252c840795da65829001811ae11070006089974c40,
0x66dc80a02c00168785e232c6d590fe3b5602f5cb1cc287219b2a0457a66560d7e804134c96348121,
0x4c64b6703b0014a5494d3603900013011836f9d86059e765d706813000046f1a0010003ddcf2f5cb,
0x4863b6a8460f051125d91200065998768460025d8103b9f55756969559594443c000395bd6c5e100,
0x2a99b2a0457a66560d7e7f2010707473c2f5804814d3558c29484080009388c9425d354963c7900a,
0x200b85b00d00001008036ddba6f40504817a1a870200d041392114904db20982d72cfe3b4730a1c8,
0x76449495016083057de58ed63241e20323c040004350a67563789e70323c2412b6a9bf81cb245549,
0x8f026001833dd086b5cb5f9fc80428720a81141375e65064130001c0410d034491a87804c001459f,
0x3b5e90a1c866c2d000f76b5cb0a1c866de97bdaf781633e90a1c85167dd97c1825f5804ad250cc8e,
0xa9ded245ef8f00c0980004c2613dd70b5e058cfa4285167dd97944a1257d8052425413001af1d5cb,
0xa5ad72c287219b7a5ef0ce3c239d91e01a75c6b0980013c2675c260008a5f5d31002f002012551d,
0x79c0c8f0904ad256a8b27e4130010a0a42900181071d975c1a120000b5e058cfa428160bc263dd2b,
0x64c463bc26001f0811af57c3c0980004d3e099833dd086b5cb5fa011cc28720451210e1302958de2,
0x2a0458f0480290e49653131aa994261259d749d921451485af7c0b25258528262098004f83d2c826,
0x4a1ac7812c00124b2748855249e282620f00060e233dd08329ad72d7e7f2011cc287209425d9b,
0x709c837c6766ca8114aa7a5ef8704b134947f40611cb85b1525c12e134004ad25328336743c7c04d,
0x3bd276686a7c0500019f1c9f0140006083867c727c038000ef49d9a0e1f00e0003dd086b5cb1cc28,
0x709c837c6766c952a8c87f6017a5ef87213018472e16c5492e5c0381417d465146a99d8103800050,
0x765cb8d5ed124957f601ab8b85b1524b9704517d1419faa22f2f038001e87c0ca140006b5cb1cc28,
0xab8bc2e16c5494d3613d3554914d825f4b241038000508bd9a7202814c000e0ed724f5245a014873,
0x608b2411255f60125453002a77b44d0004d0e04a1ad9e12dd97a5ed1485124495321fd805108d613,
0x709c866c452a1ef0ec5a32a623f52b0e8550c0c78e0300022e64c3d3f52b57c947f43b018470ec00,
0x140300c000255fdab8478d406708910a1cb3b4bd0ec002e16c5494a360d24e83a000f7421ad72c28,
0x79167785e20982d0c1d713cf7421ad72c730a1c819ca81b66504c000e13e1346d8703a0ecf712c53,
0x8683b000cb3dd08098260003060483439a00e000701f8680300006d2f5cb99428720a8098006c813,
0x454430666991c2e13400a69f212c00659984343d000300e1810e90e1603800167784260c0386043a,
0x429f758de70b9aa8c4f60a1c86683b00180435012b17d80665064190013e0e83d12cb24057d7f201,
0x82c510b90d91cb2455492e0805b02e0019f6750d13400751d713c1a74dd90ec380984d1381912d9f,
0x79c815f5fc8042e3c8534948952449140c184464720702cd2b0b80091d152e0805b0500004a679d9,
0xfa205e758c55001e312d820b8958057d3e88179d630b8000b8fa4297d80410145d91282e00163,
0x7d57e071fc804100340d001821557d7f201254f74acbd72c287219b82db16a80d7bc10145d960456,
0x34000b8cb159e56fe9a58de76a80d60df56819e3d4bd66dcb72028034002d0f72f5cb0a1c866c45,
0x720280b8002d0f74acbd72c900a1c866df55fa018f00c07000a9c6580c100004d03438161d94a851,
0x14cb21544a7650d3c57d7f0366984387d630700079563789e76a9f507183070006819e3d4bd66dcb,
0x8eda66aa1f58c34469094b8380001c78c4b608531559e5f5fc82d1510dae91c1c000cb0ba0b07182,
0x8ed931a1aa468560018214cb21299e7650d404f114836229fc8055f64d1555d562544c02e609a5be,
0x40499228367f2013c61f4544c69a6915c003e90a0582f101fc805d357c464544c02c523c6609a62a,
0x85aa0a1c27212b3d8aa191c464da484221261fd11c060840080495031258f08d16000749d96590d,
0xa82a000470185800058084957f515aba3657d07405aa119f7084002d0f24948765846769957de31,
0x86da5a2221161fd8009503157558b48f17e7ad2e0ac2a8dd5a5651108400541535b02b0002b9fd18,
0x9000785e30e05658de715c4a0852c2418e5c90d8c596759da1cc28709c8080f576caa66c6484c24,
0x8ca2101856000b4760f25f8bd72deb0a1c21a21b69688884587f600031575592e0ac2a8dd5a56511,
0x1286b2f4898445600163781e279c576a84a1592b240248063c0302400183255fd7ac471a21b69688,
0x1180e0000d4f83a9f5699f810070211b4cb0b85658de20e1f90900d000fa428160be0111895494f7,
0x380074dd9660183be0d1dc3fa2232070003dcbd72c28709c8038587f44507c944ac97841933bcf1,
0x2326a8337ee0d149d30fca65241c0013e0e80e60c957f5ef11c06709c70701b8343f3b077a2232,
0x5b1625494d4b8d85c13d3554964c213f51e2183e8401b061d9038006a8330fdfb47c527651412821,
0x220f7844bd06c000399f676a866aa5722880a1cb2f4bc3dced60c4f255d57f601244047bc1c160b8,
0x70a410181c0000e6081b4faa4aa19a721040a1cb5f6012f4953dc0e000532c84a1acf14117d80495,
0x7bd832d2535fa01028978f00e0018206d4916e6007183256017bd7d6a90706c003dd2b2f5cb6a828,
0x3830a9c1080d832e03a6f96c58a1a548425c1493e4fc170c95340d0006d32c2e8700e82c1b7a1aa,
0x39d41cd874380e00189755d62dd8743810001cb1cd0e1ad87759da56c0e000130ec0d79167785e2,
0x362880ac1b001d475c1a74c1308a652b13e0bc3d7f04304c0072c7309d0e84c5904c00040f76b5cb,
0x55c435580c67d98119d376a43490f10683675459176136b4229826907da6836270a8737154050592,
0x6c467f2013dd2b3c515031ad72daa0fd930a1c89a6100501400043795fc5f41c000160bdfc80515,
0x57c0f454b85b1523a81b0005e7fdb2039ef7b42d781e359d633e90a0d0b89f5699f81c67d3e0582f,
0x1b21c1c87fd9e66cf2084001b4cb16c260b1083de600b8bd72dff0a1c82a262615e90b5e058cfa,
0xa5987698703c0010de5140b85f6010a43479c0c61dda0dc270019e66dc80a53e134b97952b60824,
0x2c925090006786b7fdad0b5cb84d87759da08020000fa4295f091ff6b5af0b5cb4800f3302767d3e,
0xf115024b81ea1f599524a1480d4d54e8090013e091f96a9ae4ac909640c7f5152e0395b02700182,
0x6092b494b309c007fdad6bdcb0a1c82a0aa97c271344b608244ad25154506a833125d95f6011ca07,
0x58de7080277219b7fc090b585024000a0274f82412c29639728c4270012b495aa119f70a4001344b,
0x65d877fdb20b4090004e0644b67d0a7dd6379daa4acf61c1c866820000240f44b03c002d0213dc0f,
0x9942d780b16b5633e90a2b13e8a816104b289cf19eda603c0006de178c09751d7069d3764204f80f,
0x4541c7f04d0bd3e03c002e16c548ea06c0061d8975816001d475d9761c590686e2d4b774dff7a613,
0x1c1c87fda066cf5080000580f6c9ff679977500f0000f679ff7a5b90b5e078d631b45b3e90a9801b,
0x4f83d12d822c855434f19ed7d7f041699ac87e4758c34454b8064000644b67d0a7de316b819001b2,
0x2ddd3766653d4190a023720a866cfe7fdaf781633e90a57cac8e13e0282f8e419001cb2f5e178c19,
0x16c2e981152e16c085897541a2ddd33d4a22f5cb988612b039084006e5e906c21001d475c1a1b8b5,
0x8481a74c3d0fc434801b090007fe550b4756bdcb61589754ed48028720b50fca884a62280230006d,
0x2e3b03023680f566d947202872dad05424176382ecfe06e7d55d695592e4b5735dcf808400755d6,
0x67dd3765e507049608b83c56c2007272c63720182e52006dd01102e78c7506c000bdfc80421785e3,
0xb8f512d9b721820a1cb1555f5f5fc8045002c6f8e0f62e8230006e175d5084003e90a57c214f851,
0x360d54f4240013e1342308c000b4756bdcb625d575a133f8ed0a1c82d41d614a884a622801d001a0,
0x65598119d33c50422a012e95f02e3809c0012d822c8553c55f5f5fc8040b8e0ba91d152e16c5494d,
0x688a755fc804a4455575580b986348e0072ee0f3f8684ba1b0ad134c07901c002e0395b0290018e,
0x66dc17218f0a025715cb08c24134270a67d5a67e0a9721190457c0701c00436312c82a00198649d3,
0x72c2e0a1c2160062e2439056c0cd52481704b8090000903c200641b58de078821075ff6802e3d415,
0xca2f0ec06400360d54f40f00058018b890e415b1620cd52478324dd3a35406001083dc260b0bd,
0x19c20a1cb0640f456ae7f24506e2f5c998119d34108a06c00608b25f50406c002e16c5494d03c0f,
0x753e0a1cb0640f456ae7f24567e2f6097da9104018006802e751973d4bd66dcb72028080007fc1d,
0xdb76e9bd0141205e86a1c084cd44035390500779167785e21b4cb16e6087009084207fc0606dc2,
0x240001c5e7b5ff6c80e01c000817a32dcf741b937989059d5068b7764f536cec3c49201c0000402,
0x3c905439152b58514873271d972cb86b422190547216c589be996625c41807d128f2125780a07a38,
0x34c958053e0bc0d0002c421710240079167785e201c090817a0c4cb6e4070005e7b64004042a99fc,
0x4780f614a103c003582f7f1152e16c5894d46cc94780f5c5b97418b26dd310010002519543303c00,
0xfa4295f02421035ff075e00413e364e42b19f145d9996627941c125825f4b83c56c5894d46cc9,
0x34c1460d8aa9a01025f9031aa8f10724009001b97a576050000b5af1d5cb3f8ed0a1c8614a898810,
0x580034d8362aa68053e73d0812c0c5c63c4048d659d203c000806d32c5b9800f58de0789e7041ff,
0x73d71404169640c0cdfd41d15608b812d6c5984d5293e35846535281c40f00090235d2205961353e,
0x3c006bcfe5c5cf0841d0400058c1479c0f7fdaf1d5cb3f8ed0a1c8614aa2a25f042652801184989,
0x3a91b48c0c5188c8f011001083dd7166dc80a1cb6b4ce76015108100000f3e90a041ff035cf42171,
0x700b2c8b88ed6c5980c3a91b48e3c5188c74a6d65c110019f145d912c1c5f580804b85b1660d1e7,
0x640004021074180540460c10001715d8fe060003e90a57c100840d074155c4fe0453e0bda18044b,
0x653e34cd906c155d8fe3b59b7202872cbb96d9fa923103c006bc7572ced0a1c866c1b001a12c84b,
0x2c84b11996749d40a88d1287376d767aea68063c03011001a066cf567997750100000f6801104101,
0x7fcd34f8d6064113e90a5c40d814090016379c150450104400011be60c19001765c5eb8158305400,
0x2d7137019439b2109b902c0040a4d3ee031080b6c9ef93c0c2463c02c00025e178c0f6c87072010,
0x3e90a57c0b7fdb2039b97b42d7bde078d710d23e2e0134541c7f44d0313e9542f02c0034d3e0be01,
0x240001c091780b58de0789e7038307fc1910aa6804154380c404527663c23407001b20b40e03800,
0x295e8ec3f6aa04118ef64c888400a001e458c155d9e279d017ad838157e8040c8f090235d220596,
0x190240a5c6038157a256014282f024003e8fd59d7a789ed80c655fa012e0972516c58a3c41112,
0x3ddad72c730a1c8438451200a0015f5c6513f90824583029675e9ed028004282f8040d8f24d0300a,
0x789e7404fe3b47572d7e804730a1c80310b2a23c1301699409001cf6e58302c00028fa59d7a7b583,
0xb04b02c005d90b3c19b720281c1cb060bd404b212c460a99502800025b202c0a791635d818051e0,
0x12c0e002a7438b675d817641a030002c80b42d0e3740b0000b6c8cb76c4b68c0b0001b011db60da3,
0x78c1b774041018a01000791637800a02d0d0300e06ddd0119860d8a0b04b028006c8cb774046618a,
0x5c40d2d10575d08069d91c0987223c66c8e3c0040000459de132c2e75c2c13c04000fa4280d0382c,
0x18074e4d34f8096800a012a7439d713c1a765810c1b23dd9b6b5c872c28004000117a3e90a0be01,
0x1417a18084cc06005354c8d9004000040200db76e9bd0141205e8602133
]

private def chunks_6 : List Nat := List.flatten [ch_6_0, ch_6_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 780 82 0xb7e8000000000007d0000000000001600000000000000000000000000000000199818000051801c01400000000040000000018090008000000488080008000a0000000000000000000000000020800000044408ec000c00cce00040000000020000000cc8c000080c0c0a20210020022480000000000000000000000040000026000020066006000060000400000000000000004400064000000008000200400018000000000000000000000000000000000000000800008000000000800000000000000000000000000000000008800000080080000002200000842000000009000400014000462619e30800003381040000006666663d83000000000008880080087181850000000088080000000000008000800008b0e2c3030080811102220000061801d99d1808800410010019d99d88dc00010410019999dc0011e7dc705fff39b80001c400000000020000871c51c7000045ddddc08018030838c20a60e39840670260800000eeeefefcecec00000000000000021001801021050000010000400000000000000001000000000000000000010000000000000000000000000001000041041071c710600607627766636047667660604200366667667766660440000003232203830010010000076467726766670667076706767640026776404440180080075df16ff617a5d047
      ((Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 130, 0) :: F_1) chunks_6 = true := by
  decide +kernel

private def ch_7_0 : List Nat := [
0x46617409b0927b21e8801f953503e1e96ae8001f50aa755ef1020b55443169ed4e4353,
0x4cb9dd76ab7671f04a4c67000e977d74441ad74cc000499cb80800e87466f4790d0a11d0,
0xaadde679cddee7a6d51e8bec6d376f4a6600379b151d3002654ae72b5aba4009358ddb25,
0xce58dd2efb7575db2573bd0f0ac699fd5800e8011f93a974867b42a6c7520faab8582f52,
0x974de660099ee375bb560127d418ccba6eac003f159569d3ea9d578105aaad48b2b00126,
0xeb003a1b8dd6ef39567d53aaf020b555a916ea801d2efb757dceed4e7500004e84fa8319,
0x76d7ec60deb66d46fd2cda72fa2cf089f1ae252b93131eb801ceebcde6c005f51b9cad6a,
0x9ed0b7224a347520faab85eefd7ec27116e7759c330ac003a1db5ccd9cd47d80034fa4e8,
0xea002532c4b668b3d4003319e4145a59d03b39b473459ce00159d4eacea5d9ca6b3b7721,
0x5576000f1752dd73073f2272d687746d9bd70049a4b63ea803a5d674752d2fd51b9df36a,
0x5cc1cfc8966da15515eb801d8ee7826bb2005445ecbd7ec3b1dcf04d75c00bc601088e85,
0xd75c04b20c775c016ab75c740f8252623fd5709052c737bd733409d4f5e3565ecf61e2ea,
0xba803ae9c45b9ed51e20c2422e59deb601d7003a3aee77a28d3eae1d9cec0e51106a2e69,
0xcf0273af7af45e1ee5ba802d5a07c12931da00273a48b73daa3d097c5d5302514d771822,
0xce1f6eae9d809c508d55f55c2e220dd401d77149bab634689f617574769cef451a7d5c4a,
0x1df5c00e9b739d38a3399dec19c004867b42125028d1d483e9eb4eabc082c17a9554d788,
0x6896400e8ed39faf465188ea4731de69a2592c802dddaed001cef451a81f5570b752a4d1,
0x7d53aaf020b555a91634002752ea6dd770ce6633e4dd5ce16538a5739a2d51ad6d9a00f9,
0xeacbfa0e74fdc22fd0005abb411746b532a5e9469a33b8074001d0341a000f87a5aaea00,
0x3eb8801d090cf4481735f4e8177661f5ca3d3127d50e7b5430235ed6c03a000dc33998cf,
0xb5ec04fb86733faa78aea605259004867b42121ae811d13a37aae223331c27d138019ee2,
0x42a1401c5e3f21bcbc602155800daeda66fc565d540fa7ad3aaf020b554d13a2ccbba0e9,
0x544cc009fb845dae003c13aba2978766de9a536842257063135f01b164a36290035d78c0,
0xe4802dfa22e97400563068898005dafe5eac42bbb91c614cced834541149978148022f1a,
0x699fc52004ca95d7a1049318c7ba01438bc7e6f3b92bc6073d7ac16c21b940079725b3ca,
0x819b1926c003b9e4ec56f4000d4670ccd73da1c9bab634c234cc2976f29df5dc61e09ce0,
0xaf87c347876e335cc612a623fd5d43afa0bc601088e8c4b9d0d967c9c32128eeb801faa1,
0x1205cd740a3476ef88ed75fa6c91e9885f636327d50eb266841229002ed7e46ed001df5d,
0x763c1b8dd4d113ae0075930549684c7a76f9b7e88155f04ea401a1d4c98980014c867b42,
0xa10902e6ba347711a94e27d46edae57cbefd155a49920c59a7aebc601088e44466a400f2,
0x2f180422391119dc003b412a5d115bb60093756c69876a654aeb2b130ba09eb802433d,
0x6b2c000ae4c4c7ba0075933b75cafe9c156f8fbe4ad8bcaaa0d3dc79371ba422391119a7,
0x9ed0b8a240b9ae8d1de6ddf11ced3a8c544c582f181cf5eb05b08658001e4ec6eac08e3e,
0x6073d7ac16c21b5200eb8a99da54b4867a70a30934e004e28ddb5c39bb000c6ebb3a43a9,
0x7600160ec759334ec31da5b53c99fd16536c8643d50b0004263d6ce48038bc7e6f279cbc,
0x7c8972a988fb8000ce701fdc0009fd18493da1c85a8ce19f55308d2e99b184bd49fcacb3,
0x761c58ce0d3c85a8ce19f54fe9859974acb0004f6842225e334e00704867a171168b5d8c,
0x671ae8726ead8d305d8bc51265d00599f2fd2eeac125d002c1df5daf869da9c45bac9809,
0x20c527f46b37263c487e976e45d004867b42121ae8d1dc4105c00045a58e677b026000d4,
0x77069fb66b2c9bb2f067694989a534867a0ab795c44116231f5e3814801c0d4671ae8726,
0x640cc0175503e8d14eabcea0416a95565d4d14ac176bf42ab0ba8b4b260e63bae58266c3,
0xe7af582d84317400bb5fa17904c000cead3aa98cc012e90d097d1deaa411afaa755c6702,
0x974dc66007e0a76e33dc6eb8bc7e6f3899bbde6a77e7f2ebc9cc8062209b5c11480178c0,
0x9a512911319802694485ca292290016785cbe2730520419f466f4790d0a1004004fa8319,
0x9e4fe8a33898926c2929801f94b4aa8a113ca2be2eb6f89c2d910dbb14d4efa81538a600,
0x2673b53bbde174ffbf7939900c44136b8268004d2893ea0c4e8728a3090b20029cd28908,
0x100e65359c010a66835cd27c598ccdc08007e5d5446b006d785cbdbf1399b8dd7178fcd,
0xbe074fe009c94cd06b0b54ab704298029f5a881ac0119acc0a2d51340027d378c94c0001,
0x27146edae57dfa3295bbd92a44f98c5d69d8cb21fa317002a5540b53e0510494365146,
0x1730d8da9207251c9376d72be75963bd476982880002e1596ec6a176c9464c94098d662e,
0xdb6e375bcdf34da2df4188001c2e5f1398207a6df71a9dd6fb7820005ab5a2007e62f4eb,
0x32a0000a34b1950000daed9e96edc6b5d2cc67921507522d4472d11928d2c651700041b5,
0xbec403a201770976bfe212159b8dbbd2d5ad07de900c3e4a4c8a39a888000324016d4293,
0xa35f44848a1ad4cc451cec9868017000ff044aa8a1b289fd19fe24a1c4d97890b08e9f57,
0x95d724acbdea137cdf1700384bb5ff1159b8dbbdae2f44f26e575cb0494eccb372112528,
0x9fd1b92404720401b5db3dae3b87a6e937bb95d724a7f000bb6bb67b5c770f4dd3319e9b,
0x64a0c72405a8e40048402116bb222a0000c3636a771b77b5c5e89b95d71db25659b92528,
0xae581db253b32f326e1524a5146be8903b43be19873a4404521cc91c801228b2da000080,
0x1052e9904a95502d4fabc085c7fe172f89cc40ef873b7dc6eb77bc10001ed717a279372b,
0x3ce911823a3108cc008240aa859003097504a9550dd02490e401288ecfc5c0068348a659,
0x52a38a84bb7d08a44e4e1fc01c5c9f35fafbe7285225d7cdbc60f27715192dc6eaa16311,
0x4088c3b99c3dfc5480d24390200a05183f8e3fc46cefd7ddcd231ea11434c06046c10200,
0x64902234638ca6c3737ea1800a547150f16f4e149040033205923218239231a7dd9d0200,
0x3f801fafb50ac000825022ce3294844634c9500025e7837a41931150002e73b7ea400030,
0x47a45425a801de54b7e9ca49c2813b1eb3002951cef2a5bca4b0b3e4e127f9e4ff181f,
0x59a65d652b78557567483f63cb59e50a8ba64082027b0d101b180b056842600864268aba,
0x8d32426007ebed22660004f8a66c9d0f9ab01251b9c52b7974a8f2773756279392302600,
0x24b0cf52c84d04815ea1a862450518260045998f1615e802231a64a04007f0999acf11,
0x1d61d82005f2f540bd0059dfab07cdbf48eb3b6ab500b5f000e3294828000241f8770886,
0xa051a174c5ea054a8e38bbcfec1c9c2679768a4399213002c1f36f75857518c12eb8301b,
0x591f18f94163fb55ac8db70cf8c036b837848b465242c0043a28c95e8002d4fab84cdc86,
0x8b46524c1002950471779e27f46c2df938249ed0dd6bdb23f6e7a68f7179bce2ebc9dcb4,
0x2450ec8c97e9029f738f7179bce2ebc9dcb26e32092795332000c7ca0d5fc8fd64559000,
0x64f14bf0e87f37677e50f3a5e52b7974a8f2772c564dc3cb1caa35478b000a09fd18487b,
0x65801031aa7d61925f87a45900016239172f3c2426681a7eccbe2c000b190818d2ea9f58,
0xc2b061417bc61032d4002c4f28c591ca8d27e54f448ce0023991677e99a9d57488d206c9,
0x5acf27f42d307f5c06c602b420ba65fe1419bc37c01cde736800f2773759cd8003bca9a8,
0xbacb08791f2998835730023cb59e4fe85a60febb5e060f63b3e120f001a8d82eb6b8b1e,
0xfebb1806760029f581a32606a17595a016f6f87b8ada2ebc9dcd86e375de54d46158260,
0x6d175e4ee6eac4f272461e4011e0f4f200c9180d30b865f42d7c00779530a5e0a4f687a6,
0xc0a943b79b0a46c003983940a31e69d571a32606a175be6dedf3c80160f9b7bb17dc5,
0x5f27142b581f1592da36174d80075be6ded45f000d9852f05edef9e86a1830ac25e0326c,
0xb9e90ec1a4f1e54aef362c0fef9b7e15d93fa317a3dc56d175e4ee6ead1647c360029d57,
0x616fc17a1af5660087c5d927f001e4fe5459dbf26f9581f00185bf05286bd3c802cefd,
0x40aea9fc52fb6b665d6c04c00ef3e53aae7f59952de524e285fb93d393a133c9fe303e7c,
0x785759cc72a8d51e2c000b92a8a95c7eb96076c9472f6b8bd02752aac1058cb361f14b33,
0x606f10a360014a9940c69754f2b5bd93c50b17c5b528736b6704bf17648f2c8371dcb1,
0x6ead342ad1595efec4178f9928c8a50f0624a30dd5a00a755c2d52aac11826c10867087c,
0x6e5fd021da343969831a909888c1f2b4002a2fab55a00d393a133c9fe303ebe003cba0ee,
0x2a5bca49c3c2fb8ada2ebc9dcdd56d3d68240ee10f200a060a16b4002b542312d9feb0c9,
0x255ec2c77d76be7c3cc10b3524905a9f1016000f3550b53d68240ed0f0ebd3c8018279,
0x1ae11883e658029eb41207708be0003e08a256802a57c0b53c3ab43c801fef4b56b41e0f,
0x924a720d8aebb9e0b116001de54aed7ede1f3894b189c27715b45d793b9badc212311e47,
0xc5b38002c8ecf27f425ec5227763cab57c1665a9532ba2f8b4ad6ae2bd1b4a22ebd9e5b3,
0x6a338a49f581feb081b4c93200ec25fc2e0e00538d8210ce11a800b55bde80b4de8a3e12,
0xa1af62787070002d5599b261c0e4aa28f98759bdae2ce17bd0a4a357a201c008ecf2ed13,
0x3f85aa5044aa8a3b0d9e03eec0e0053d69101250d7a7956ddb0d1d3f8001d4f5a2f8481d,
0xa94112b1d07cf01e00a7ad22024a183d2a922c8b0011d86dd8f2ad0780058edafd8dde0e,
0xb70972279000c0a4b0b84925990c68b63f204da91e96eb8895ed91c487c4997160005816,
0xbf834f2f92b4ed512c18e5d921f30ebcf2004fac2e031924b3218d16c7e41974da903ef4,
0x28c612851002311e513c801db5cafd8d9c11165d8f3897b5c520f49226f1b1f160004817,
0x94e4348746c068ba516d07b8a1a00576c051793c1dcb13a00178c02e909b4793a4b52f74,
0xbb3d83173d701b4c5e93e8b3a090c00058a54cd84685f1695ad4c97a401449b7b47d2124,
0x2111d1879003e4c36427715b45d793b9badb1b8f91874005ff081716002d56f7a150b8a2,
0x88b037af3a5d860cb0c000e89c27715b45d793b9ba37653108435479d000371f2306e00,
0xc1973dd3f15b45d793b9badc3c868011d9e4fe854589c2da81a77d76be1f38bb71818,
0xe8018bb8f6d42c11c5492d5ebb4040003e71c606afd850bcf4e96f2e3b03400089d35e74,
0xd74bc0da60d001df5daf86dda1aa3600481d9ed606054b5dbd92524e1885ea11517f439d,
0xd00036d82eb6b8b1e0f50a8a510f0027f46c0478493d08715b45d793b962f0aee3036d8,
0x7595adec98006a53a40f57415a19382c1ba6c2e882012d76380d428f715b45d793b9e0b1,
0x938b63ca554716632c34b695e5d293c9e180bf371bab7220d46ec404001daa54cd84685f,
0xd3b5dcd8aeac5e01a0057ec7906749c5a5252abe621a0002121240d572bf63c862f1ace,
0xd3bebb5f3888b184be2b68baf2773746eca6211c6a8c531c81000484923d29e2b68baf2,
0xccbb455a420295055d778200016a95543095451f182f6b8c7c58f4044f287831205e8d85,
0x7b47cd423c5e65da2a40038000e0453d68be1250e33134aa298386aabda3e6a1808f16c9,
0x4849e62a90d0011c8b1a17cc0c948dfcc55832060014fabad17c240ed0eff134aa298355,
0xc5f71e4dd6e1e4882d005c732f428a6de4f08fb75b8b7c59108435463107c1e0025514f6,
0x89cfe85456a0b216669dc9e58961517d26310f3d945897a5b84821cbe28450abd8172320,
0x7b255451d89d15e96e16626161d10e5f1422855ec0b919062fb8f26eb70f24420000351d,
0xb4c9e5896150727f468e8903ac1c20700040b8e65e81ca026e173155c762742160783800,
0x76d72bf637787279438e8928095451f0350b33321576998820002d644cd26c987d3ab066,
0x824aec0c27b04d21733c2215218004c65ea909802946c07000274a6283c100e0b54aaa18,
0x95d81e0c24d299ed733b972df990895c19af6231e0249c9068008e498c62e45070b92a8a,
0x8e85fb495456160854b7b08a4f6b8a8de8885787000302099e7f468ec789695456031904,
0x228385c95454125760613d920a09fc783c000e0c228419f86a3aeeae22b012b0e0027943,
0x9e068001a9e50e3a17ed616c89c2a5bdf21a000c0821a9fbbab91d45602561a002a26631,
0x8958818009e50e3a24a3228e36095d29681e00452133c0e0002c34a9554301e0e06a2909,
0x4561b018c3d0fe5686ae581e0c2bf1b90952771e1ed714d29b32f4062bccaf3d7985b701,
0x94cf1211d4aa29ecc51ccaeb925060027f468f122d2a87d878001e18104cf3fa34749695,
0x548caa5551706294485a060013bb4a043c009e50e3bda4aa29169654a2038000e0303c41,
0x95e3c5a2d0025952881800294c585ad1ec48b9aad102d000ba94c58983d7c2a004be6096,
0x16a051c931816fb53da613a398f55c2c100016a3ac86f244f680501680061da3c4f6c04e,
0xcd060000f5a5fc3a0c0070b97c4e602176bf2621559c60d53eae0c33070301e15255151f,
0xd8078001baed81de0db1cae4ae20e0029f5733032575cb0494f018c9ee777bd0d001d058,
0x77c5d98e53e8b400340f4bcf63da05c9ab0c0f00039ae0850c4822a057616ef4933dea28,
0xd707ebaef71496478d0d0030ac10f2385a1cd70428624a042d24ab43878012f3c0f6bb72,
0x92c8f1a1e003a6d76e2e3d1ce9648a89365e8fd303416a9556097f0f4745d3c9fc4c5a1c,
0x1f8023e1e713b7779bb1e2f729f34b545fd6b4cc56caf7a5bae2257b647121f1265c6400,
0x12087150abd8fd9f5e134312d699110000edcdd8d3e311fee777bc1f801ab911787fad97,
0x7298ab01d32501570b0e8023a2e9e4fe8545a503e270b16350cc324da91e96eb8895ed89,
0x8fb9d3e1d76d72c78b958acd34abfb045ee56a9f43a00679f773bd92d73172b34d29822c,
0x8e8aa78400025514f6b8b9d329f0c0c2565ba503080000b74aa555741012a8a7b4106171,
0x608f5cad53e92c011d174f27f42a2d281f13ea0b1a92f1e99a776999941aa490053eae40,
0x24a5514137b0c2097173b5c96cc3eee77b25ae4ae94c1163947a1a003b6b963958ae957f,
0x74a659ddb01dafa0e001f772afdead4eb25ae5c256ba075a5601d000688016e9076a555,
0x67ee56bbdb8496b8ba95da694fb3e074000e258741c0051abd104000075981d000c5ae45,
0x2b5a83a004aa29ed04b8c7de8e74f9001c1d76d72c78b958acd34abfb045ed5729f41c00,
0x2803800324da91e96eb8895ed89120847f8a67d7a147d5d5eed226912e056007dac150e7,
0x474553c150002dd2a9555d00e8e8ba793fa1516940f85c4c58d40e8ac83d4948f6d2d5,
0xb556277f16871c5ae77d743e080003a9f571525514f6b8bd1ce994f900b618a64ac180c,
0xa28cc52240600011b5db06818e9b5db8b8547a39d469b5097a3f4cc2c745c2a9e4fc3c0f,
0x1ea2c801800345c67d0d000e241aebbd98e13e86000d3721f41c00df0201000a2476793f,
0xe08f7817f05d8e4bbddcb308d8460d542c235a02c011d170aa793f0f5281f1316038301a,
0x92eef7bc011c10b3524f05475ae0580035c11180138400e000f15db03bc152bccd281e1a,
0x95d72c0f473a655ce83b66b32090a801d36bb73d1cea24dbda3e180e02da60edccaeb960,
0x78687b0fa8b057c2c0c002575cb0668ec09cc8a4009e5721c300069838fa2e4aa29ed71,
0xb763b400615802e16987d622229006f7761c0025514f6b8bd1ce1c4ca7e5ee8b8060534a,
0xadcf6ed00185b2c9dccd999b768180160cd07c258e168013e29964c6c19a5787c24f4,
0x75870011f0f073720652d9116998d1c1cecccc3ac0c00740180c008341546b873dc5ec2b,
0x761e0ee4d298aec4638e0660076e6c6400209c199987587800a5b222d331a861c19998,
0x3000641e0f000fa265c098001e664ce77659657071d819f67301e003c787c5e3b7b9038,
0xb55bae22508bdb5b8912087150abd871d0260f27c532996572c0ed0fb30718cec0cfb398,
0x58036bb605854311d170aa793fa1516940f0b54aab0b89868462c6a7007a2b0326d48f4,
0xc48cc26004526e3a2e154f27f457a5ba9416aac2dae69524b2416012e383e15006a598ac,
0xc00082131525460130005aa55582ccdaf6509cb2615c172bfb34a7a5aae39889845edad,
0x14c3ea90509801768509b098a2e41a2952189e4fc821300054313c9f84c26008ef252a30,
0xc5d281f0c21c71516987d520105d8a59700d1b3db0fb3150582a004ca7d461376d72596c,
0xae57ec72cb60558a2e95a282a000aa29371d15515e96a08c335b6980054011f0c4ae7f45,
0xaac147733b2bc134a679b64af6ab7bd014a2ccbd83c004a8c03800628b92a8a1cc943400,
0x9fbd2d571a505aa55520845ed1399a5b5b8982d97b233cc05400189e4fc82960e0a82d52,
0x1603c007b865002a00098554a8be4aea7f6c9484c001576aed0aee0d079149b8e8b8553c,
0xb605550a587d3aa35499aeddb5c07a55150495dfe941460e1026008e8b8553ca53141f13,
0x3b5df5f0d000e241aeaedde15004bcf15db63bc2abbed50e289387c5ea2140004e5e3d,
0xa2d298a16aa85617137a5bae296523d84b8912087150abd93d271734db25920b06383e1e,
0xdeb84c0f00120c64fac5ec330ac5064006922e384a4d53de6142600229371d170aa793f,
0x9f8540c000d2ec3d1f0c4f27f450aa59301c170a81f4a6285aa555858652717b64b2c01f,
0x3585aa408a24de11458581800688256c1000060200dc2e5b0d8dc4e602c261407a2f933c,
0x1e169880f003c9dcf0588300139a81ac2d52044dfa208000040403994d670041001a7350,
0x2834001f0debb1db102c0af37e07bc9dcdc589e564c7368d4aa940980178c02111cf297,
0x45f263c342b5bd20bb64e89eceb800d82588c5f6f4213ae83419b107c0af37e03843618e,
0x19f67301000295330cb08376c7d73dc772f67beef10e120f4d2c0d007081a3d233241a00,
0xd81ceb9601686c4bb17fab9cf6ab8e81ef65083c5d4b93f2260eaab465a2aee6684001d8,
0xa801876c1dcc2f2ab2785001b63eba373bbdeb877dc0e9ccc465981621c0965593c5179,
0xa2ed92edae62e5812d10620aa34b3e79214004eed30c0c0026615e48512c14000c468a8,
0x22f931e84b82c8f67edcc30000d3beba8bd3850003d23324200006840283d233241a00,
0xbc93d26ab4386001c98f425c04138d76c0f68260de043b9e2cb96f772694c576231c6e19,
0xdeb83000068636c7d74ee761bbde8a1c3bee02ac46e02c83401c20805176850c0652c98,
0x604c000ae171021c5e393034efaea2ce20a003a6d7b00c575de0a13e72f399038280022,
0xc5cb025a20ca7d602905801f256b4864009c45e5601291b3f5f36fd9e89ec12c462c275d,
0x7010609830980064edae27d472c828a42000e172f8810e671417c76d054985d6484ddb5c,
0xcab9ed50008eb4120074041993309a5a0a3b9dde6595cb066812220c04b338e028240036,
0x76d8dd1b9c58c9aa124f8bf3c87eb2db2e4a0c028000d0502c123d233541200ea344129c,
0x76bb818b1aea30e40b00572bf8b223c0249a5323344578dcaada0b006d81ce2e90742bbb,
0x3c9081e97bc9680fb002e383f6096db637184a014016376a65d7dbd083000f26e3748e0b,
0x463da09831bb106aa63901d2c662fe5c0a008f425200700295328b2f95a3da2d9849ed88,
0x64a44c9583101c000ae172d8dc45ff302ac905af1805d23b6b8a0c17815db5cc5f708988,
0x1a6593a9380ec75f0208dbefc5403800f247c42320872c1a986e35620280014d3a38685f,
0x713a5df5d0c00801c2e5b1b88bfe6069df5daf8883607e2b68baf27737414d66e0f86e31,
0x30225d219ed0a94c5125028d1d5a42d1a920b05ea555a4f563ef58545aee21bc0240a07,
0xcca6b380201804d06914e5c01000040403994d67004
]

private def chunks_7 : List Nat := List.flatten [ch_7_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_7_ok :
    checkRef 3 9 511 31 418 64 0x36800000000002ff00000000003ffe00000000000000000000000000000000000000000000000000004000000000000000040000000000000488080000000a0000000000000000000000000200000000000000000002001111200000000000000010200200000000000a2020002092248000000000000000000000000000001000000000000000000000030000000000000000030003000000000a000000401018000000000000000000000000000000000000001000001000010000010000011000000000010011001101001000000000000000000002202000042000000009200000000010300125b30000000080400000000111012d930000000000010000100163858d0000000011010400000000001000100001a2c68b0080118023004600020000026ee6266660000000002eeee46626000000000666ee6662200004104333311000000082082082080002410412450e666eeeffe00010000049040009208240040241240000373337777377000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000820000520801861b0b1930031108038911911001000011119131339000000000031111000100008000000330013031b3090233810100101008000131080001810800074ff16ff601a1e00f
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 130, 0) :: F_1) chunks_7 = true := by
  decide +kernel

private def ch_8_0 : List Nat := [
0x80802472c7fcba60c67f801c6db93bfc00037fc05c603003c5cf0dca801fb1478b4e1b94,
0x960381f2a8f865af4b36b55fe0001bfe09066400c00ff0749a550170b8e5cff0049e64cf,
0x850721d196b41000be44ba9ed0a888721ce67fc0636d641d51ae0f8fbfc00c8631e20200,
0x518b7369f2e0b60001bfde0fc7d3d9fe008244da50986c55bcf06b45e321c78001d4f6,
0x9683a544c70abc7200429c8b4b2b25940c130005ae61009d5c20000d0722d730804eaf04,
0xa14121512750f8210d8b5788039a416c90ad67c981a1bae5900e3900349066c1cd582b23,
0x5804d6942b98342600922553f7c7bdf6fc5dca654ca707a3a669386151d7eff5822426b4,
0x6e14c006538451a1269483a46ce3694db9057a4d270ed47a6ef8c2a3df57f7e3b975fe2f,
0x531852a004b29cc09f0024d318dc72540142b9834ee007a3b6685b003f63ad02d0020b31,
0x46980007a3e16522004864d229453184c200c3e3f1390c562f23924aa7f1d8d4864d2294,
0x4680128934c2deda4715268beda6ea34f8003d1f08e47001813496150a12294001805c34,
0x2d9f85f77672557f41b905c1563a69f3118ac5a34c0a0c7635382a1424528004f28f1b8e,
0xc9185269500651a7098037d3e004ae2f1895002413987c462938002d361bf184db40f6cc,
0x6fa7c010c6fb9225020e459e2a60061f1f89c82552a00cab4d3f096837e669f0062b2295,
0xc562d1a605063b1a9c150a1221700498b49f4aa99a07b662fe837205c8ca6f18b0722559,
0x591c85000c8e48c22500361bf504da51a1352d9ecfccc5fd044b72055dc2f4d6758cf988,
0x3b8a006615f1f02e0030c2e1ef67e44dbc61003460289753d9427c003a9e0fc3080168b0,
0x8b256f81c0a86c670a895442efd5304c00178e96a52c2a3b3ac8bf401d1e9349c0185f65,
0x98b3a4b2907389a13309801b8e49183a4d336814c0102803902e0009a7c1d239614de395,
0x461800093129dc00e171b78d85a0041e56c7914b19c0e954a1c439000e426f78285ca72f,
0x6c330667ea88558e4111cd66f4d17ddeea775c981305e52a305450238a800604d258745e,
0x1780192397b9c0f71d78e562cc4a0d1439125fe1f1edfc4a3f21594ce28b60e0d836472c,
0x8d35c26008a34e13156fb5e311a0e04c0001013e5fd03098a85e170201000f7ca3f628a6,
0x1a8cc0083410fc5e0077bb6762a004b2960e950642e0000be5fc047dc402e1375c28390e,
0x609295c3f7b3ccc8470000e10b41f801a4e6018cd7546842c16d4161d8d5c541a80158ab,
0x568c08e0041b58437623d1cc0035a2c28c470016d5cac253b8de60003d9e6642d8018482,
0x1a81eb0d0612b6c8301a80269379d91da4e61a80eb0d06151d6148a32d175425601c9164,
0x9ad7034350040560c3a095000355a5196054a3d8d84b6ac0cc6a00a15116148a31549135,
0x182e15b86c1e145e00018d506d610dd87eb4a32c28ec260a086a00690d55cac2a42078ba,
0x37c789430002d05f475fac10a723b07970ac5596e70510d5745e00612085ec12553272ae,
0x4bd56f97d600381f26955f9c4192edfc54471ab9906d610dd85e307b2b9f44a631a45e00,
0x3627216bc51dd72b73a9cd77352e261545e18001d70a888721d1669b5cce6d74b542ec7,
0x1f8028a4911cd6d806b5adcea732e0f00098551786a006e48e5a4b671e58941b62ff0f8f,
0xc3e3f1390c51dd72351e11c00303f0fcf2c4a0aff0f8fc4e4314775c8d478300031d9d22,
0x638fe58a4074a9c430000bd449d64bbc553b18291c87e239e58ee2964a81c2f0031282bf,
0x8b08c53359bd69721992de0aa603f941342ebdbe1e46617000b85633180007539970aa00,
0x650b6466b6e166b45f0019916f276cde862316c8d00dc2f800be5e4b14000df72449001c,
0x5297d7337af88d00dc1248c48002faee6b372e3b5165f001fdca3a8b4e8bef81c44a8636,
0x3db1283455fe1f1e92c4e41d82469c262adf6ba65b03fa5200822400628ee35180b94850,
0x51eda126a803a47550a82800e46e35e470e0749838d0ac8b800bf66506e40a050019270,
0xa9ba9c525950b96942ba0341a003b5188cd9568b8002e051b4e0ce94b40140069b62134a,
0x254fd6848a104401483c364b4af2f8015cad190c0001019cd5742e0048e59550e0561556,
0xa404400ea73444d200250acf0af26130005f254fd6848a1190010a89559d411a58c0a85f,
0x578562cdb41cfda5095a0b82135c0ae820000883c2f53181509883349927f095a509a448,
0x8c8a5a2e18040d283159355e0d0055aa60f17000a810254fd6848a10400078a4119c353,
0x1f5089078a43855e32082b17535ae0582000c0bb66eba08000daff6ab0160890683a54e2,
0x603000546448a585f950382c00582f8066108801d4401800d60109f95191222f84000b4,
0x86c462adf08a242c109503a47550a834015617072aa16001da8d3f0b2b460d991496ad53,
0xb0401d2aac864395a6ad3c3e8e750808003b52d1647d0680247550a84000bf3a035a709,
0x69d58ca700ac8e5ae96151ebcbf08a25feea181307c0c050001b44a3b08e0d384c462adf,
0x98b3a4b2907389a133050019239060005e244ba8af97dbf176fe0a06b91af0e8a8721512,
0x9a954c1165b86e4d6b0a48c0c4bb604000eb73c441a0000809f2fe81810260a06490a72f,
0x204c151c648323b201f9a8f2c4a0aff0f8f4962720ef154ec1b8a239dd0035282e514bb,
0x1b982cf690b51ac6c0b00226c867c795e5a0b00160be01bc1f4fc7b0540001013e5fd03,
0x2c56a2e1700126901b880400039a197a2e002f176b74309000361c1984000566043e00,
0x182e04d349bd6c4820100030383180017182addbca226578980093480d87071228c52c2f,
0xb3990426002d164b8b559876b64289000bf0aa1c2cb414214e4761db52d346223a3082e,
0x254fe725b59112ca1e00090e47d5b3588539c23070482b7b9a92079adb8341eae01c0003,
0x6c2a237eac1a8390e8b176fec0638882f76105068ec4132d00f8119aac3e304116b08c1,
0x5c61044723eac282421200168ba9adcc242200275257c2edf6fc1f000b09699525f2faeb,
0x5b90ec6962bc5862cd9d395b54035bc864005dcd4aa608b15c5c003f9a11862160030382,
0xc001762e9adc42455301722d7521d3874960c336c42e005c864bb174d6c6555b8c80073,
0x171cd6e43b5a580c3104dceea2866d9430240004813350480274e56d500d6f87958a9c18,
0x4b024637566ce830e56d5c6806b2bc59e42800093017dc3e3f1390c51dd72351e02c5832,
0x1e4d4162e2aac56b4417001269ec46286400c3e3f1390c51dd7235160f0162e39adc876b,
0xa1a45eaf89c13a7a12bab347200389b9f0daa18e400e5168ea2d434b0d9f031388dc00bb,
0x40884b93511d09687d9fae1d4e6b00f8013d65246e0c5a2818936c1d0012c311c8d9c14e,
0x5808e6a12b9ad0ec721eb51713c1e8018b6104016d63f000d9c10d8b53829521d3e0b37a,
0x52270c63e000dc723e3718c0b451e926976c2c914e208000fd10cab08200b6b028028345,
0x1f3ac1b7e85444ce5dbf8543852874585487ac058417610a0dcc336951974229a8682c00,
0x910448373a58eed03f1e80cc212000907a3d0034582871f8030f7c58df57e794431d814b,
0xb0a40049b60188a712c85b1e90c8094710a893ad3aa423e2854239a8a4f389be19c24c7,
0x950785249095b12787228c82ceb850642400401f8549d75836141c07864a516b65608a2f,
0x9204d6562e3829c3a09000243670538745909000d47906aff0f8fc4a4f2025c5058000e,
0xbb08506e619b4a8cba114d4341200275489c1514a24673f13c4e2c2491c4735145b06445,
0xb31e452c0749a541e093ac1b0a8899c380f2905e1d1615266b17c0fdf5817ebf8544c20,
0x79482f0e8b0a93358be07efac0bf5fc2a26105d84283730cda5465d08a6a1a0a8028345,
0x7c165025c9ace047422c2d6f23f0400cc208000901008001b80a6302801d60d85444ce1c,
0x9168b2109f422000aa75489c1514a1512339f9d84f138b0517c600c822051b3829c3a,
0x16014517c70300643b1b4362d6aa7051663aa93e0b37a0880cc2d1608fd96a875398de03,
0x33d62fe1c0785e1d16150996807198c15683c20ac06002942a24eb4ea7054673f3b09e27,
0x55a0f082b0280024c43cb1e452c0702e4d2a0f0228947b900d32a4be5f5d60dbf1761511,
0x85444da670e03c32520d43a2cc70ad0689471552d3358be571881fbedfafe260e81c6630,
0x639a8f20d625053abfc3e2714352b45836149300c000e934a83c054e8a8bc8c02801d60d,
0x6b12829d0b2ff0e2a2f11d73894562977351aaa4c1161a01400035c9fcd0bb9a816472c,
0x5a01c663055a0f082b018013a9c15179727e23a116e43a2dac9206b601801239631cd479,
0x934a83c067583615113699c380f0cc3a2cc7290568344a38aa9699ac5f1881fbedfafe26,
0x8b31ca415a0d128e2aa5a66b17c6207efb7ebf8996807198c15683c20ac0a00018141c2d,
0x30013832728df10b5c54e8e6a06681c00b959a70643703001d60d85444da670e03c330e,
0x1ce21638a500c5107a1f01c0144b90eed567030b172b34e0c87206000180eb7398b96a98,
0x48c6eacd0c4ea81716d15e2c6b79024009c190df10b1c528062883d0f81000162e53832,
0x78180e080481801410302c0c005c8f0160604824009851e23140f000b8e6b758dad2c37,
0xa1b74febb304d40e007c3c8cc070003a4d2a0f0153aa41519cfc473cb1ca5228913c4e28,
0x204c151c648323b20084ec060691cb18e79625042cbfc3ae5309603c5836149300c0007,
0x13e5fd030204c151c648323b200800dde9d069a98f2c0749a54050f0040001013e5fd03,
0x1
]

private def chunks_8 : List Nat := List.flatten [ch_8_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_8_ok :
    checkRef 3 9 511 31 214 57 0x1b4000000000017780000000001bfb000000000000000000000000000000000400000000000000000044000000000000000000000000000002440400400005000000000000000000000000000000000000010000000200011000000000000000000000020000000000051000001049124000000000000000000000000000000000000001000000001040000000000000000000000000000000000500000020000c000000000000000000000000000000000000001000001000010000010000000000000000010001800001000000000000010000000001101000421000000004100000000004000051d180000008200000000000540015c580000000000180001801b2c6ca800002001181060000000000180018000053674d802019c03380670000000000777322333000000000073775233300000000013277373230002002015555540000000104104120024880020000027666666ee0000000002010000410402486010080080033b39b2bbbb3800000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000080202002080401491011440800805090400040000084855414800000000000444040004000800000019000101585490001c10801080048000080080000c44c0003aef8b6510154000f
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 130, 0) :: F_1) chunks_8 = true := by
  decide +kernel

private def ch_9_0 : List Nat := [
0x3f52764dfb00106405987e8004b15b589664c57129d23471066619d404ce475a4148ad4210e5ddf9,
0x261c81a01f4bdbe0842208cbe2f400274236f81f080bd07c0032cd81e8791dcc37f00042c375a898,
0x7180d0e5d77f8003c4de1e8f1000c63487a1e47730dfd000421149126c716343e05c13761fc0dc57,
0x1c08630070005541d95804003f86d62e00001987180d0e5d77fc003c43f0f89b2a13b624f63ed98,
0x26ca84ed893ee0074c070360166d1f7800862c1704d977650d2f400675cd01c07001cc74d3774c00,
0xa52a0b2220b20018b05c136f5d80842208cbe80800334db1e8791dcc37f8002f5fd7f8cf0fc3e,
0x84222fa0400203666042c85541d6f714fa80c0042c5c5bdc53ea04000080b1d30a4b242c5c71603,
0x7602108c001e8791dcc3088000842208cbe084002c85541d6f3e8f6654ab2b8f817dcb26c494b5c1,
0x152579bb50879000f1088232c8773d902578770019867203810171dc0042c5c578fe7141704dc1,
0x5353f2f8002c87a41d1301dbb74cfb1e8001e4fe3edd301c086645580421714ae05c5f7049b4b47a,
0xbe2f0f43fcf15a11a009495313e008004552b008f1000f5400be2f8004591846c9630c0000d4a,
0xfe2b9c52ac6805cfd6f12f2741f125cb07c007f47708c2d3f8cf74cae0bd1f17c8a748b012423,
0x9986700d75c68228771716f07c2307c002c8555bc1f1dc7a33c770010b41cb222800320d508868,
0x57162438100457b5f81e581676941b1a5a6339b57a1e5465e9799747a9e71e0761d5fa2f5fe808c3,
0x4c55c52c1e5816e470230014e5952c56d5f599234e91c5b16e078230010a7e494269085dd8250131,
0x3f85a62d99070216f4b0000ab655c551c1c04caf7612d085c11e80071da741424094bf1dc0008d40,
0x2bc214b5c1070000dc345bcae3f9020018b070146f5d8084bd0010b1702d5bc772c0ae1e8342c000,
0x33d2160d0e479ba3d4bc3d0ff3c40e0000d1549e790a83f58f4e0210007a2ad957147751c1c02199,
0x4591b2ec1c2f0f540169008003d0ff3c41c000fe07021661cd404020391646dbc2ec963f49e638f6,
0xbccf37822088000fc2f0f8a80bc00090252fc240002f7fc2f001fe2c05529509038790840040402,
0x3907424a5038005bc0e038000d102295070bc00088421149b2443e1c58d7f073170342b822001fd,
0x249b24647879c754bc100457b5f8766941b1a5a62f4026619f0350575db5091a7089fe1a0b00bc21,
0x54d694e42f0013a48d70088004250f5dc21001404c55c58970331e87941e581674b1e97991c25dea,
0x728095cd1c3051a13d4c024003d5002f91b5a553489305ac73000b312c4d28868000f5400be46d6d,
0x12c0084d001666fd2c0704d2ed9e4581c000f5400be459645a5304a1501dc002f0b33d0ff14026,
0x3051c139706a93c6346812c172b1846f4f966409024004684f5304f00152579b74c8790000902009,
0x471860417b5f910601884981c0002301154470170015c5881e5812c0080200130070501355b57c4f,
0x26890328cc4417b5f53c6290e4d4973146b134000710a56180421776090e0417e5f126070005e557,
0x242f1cc1e05c002f0b33d0ff02409000ca3313a268904417b5f53c6290e4d4973146b138004b04d,
0x417861920134005ed7e441806212613400405050241c000170713107c4d56d5f1390129ca04152f,
0x59d63078230000153d5613404545544a4040004d42958601085dd82438105f97c4984d0017955c4d,
0x3343b13c602b8981b450000b8254a52144f0001b499b9134000054853c0408d5d585405954e4e923,
0x1b41406813c7a200e339c3b14000360cd0ec7a0006c0d4d83343b2b8981b468000c633df57e1f7,
0x482b1498b1411d6ada82bc4f1a0c633c7e180b9134001e8582b03b33c68200ba2bc0039cc81f0ac,
0x1b00013c6c2b8b9260861a000394c633c7e140004a52358c1e59d3a3504d5e97e04178609086e4ad,
0x480ad148681b0af4e967074166b1a81e8580d4ba1b00039c3b6e5b8074af0007e3203b209b96e01d,
0x1b17b5f9b60781b59d3a6e0b0114cd2b06c000b01f8c80f89b2a0852c00039cba0f8b0000105e182,
0x480b31c89b2a0852c0006e1b9074b30017e6d81e06c4559db9481780b83770d3b215952a05a2c000,
0x781b115b92e9205e05a170112adcd15cb0000100d57813cba480722ccb80007c44cb0040355e04f,
0x134004386c32cb04e967079b6040355e18213d20058ad149a8160ba26ca82146c000ac2c0b85f9b6,
0x7bd9d7c5f27cc4d338c54750c4cc501b1775e97d60dda421202b42b62c3c04cb06e0cd06c436d868,
0x3347a66c38484981e8001a0801e8b00011d431202b4b30ac5216d8b6a012051da1b00029c9a7e906,
0x2cc1e06d675e85216c126a07a39ce32bcb90e1f81a121319f57dd9b4d94124438000b0318cf1f144,
0x1b58d233391d431a80481476812000105e18242094291fa419ef675f17c9f31b0dd4a52358cad,
0x491272606c0019164c7417c0039c462e4b549c140a857751411d03f78814000d866c5f43d3664c14,
0x1dcd049b86e4130781558d7860d2333850475a80506c360cd0fc3e2a09b21412000ac1f03744c5f,
0x1b0000503e445b806c4358c3f66d9350452001244a8980fc0013d2766dd450414000ad0ac5216d8b,
0x2a640a142cfb5c8a1000d8334521b12743d9b4d9416407a0004f0f9116e01b58c3f66d3650590,
0x31c832ec0037ce23c87d2e00009477298a312cb0000420cda90cc0015c5a2ac57000a164dd442caf,
0x22c002dced3bcf320cb7000b0095662dc7312ca62dc002e0bb2f0e4398832f0001ec7d324bc000c4,
0x3ec3370c2144cbc2dc8b2f4b0095661cc12000d034ce820cbd00025298a312c250007b1f48b50ddd,
0x7c8124a4ce141b0431205e1831742e01dcd7307a2b03715c4f49c430d0af6c4455055c58da2565a1,
0x108439770e000135403513763d350e17b5f812421265dcdd4381200094291337e9067bd98675f1,
0x1e83e0218b13d2743c5f1e8005dd7a5f5da04d8b63408134d81484d0003413d0b168712b98e4a84d,
0x735a11085619c9319c00360145f84413d1f43d9366d41050001e97b1104f0512743c0862c5f05000,
0x30c70000bd0bcc32c13029992410bf001a0678482c0001145858dcd1085624c7a001931145850563,
0x3cc831c0002fc8b12c773b4ef3cc8312c001c0c0298a312ced3bc8312c0041048270fc4d07000cef,
0x6546d62d8d0202b069cc2a9d0199af12dca015be1c02f30c2627ca64b99e68c59014002f48b3b4ef,
0x10da25049b0cd3b58d670781a0017e0400f0d41d6096059ddb13d0919d2a1e8a826dc0490854ed5b,
0x4c2f0002f64c451d16362c330adc32a82e0b80042c5a0bd274a8ae12c0064d5a5042f0004f0d127,
0xbdb02dc253d5002f884591694a1504c1432f425000252f47b1f54377425000620d8ad0ac6462dd9,
0x24c43800536a4110004d0500512c4f0683449c43609b1040375ec2e44c250446a01dd40140057163,
0x55831b10f044001f01142c5a5698e4d8110004f5d8fd045096418e1d18b0b01100182040375f8ab,
0x1e89b4ed5565600134000684f49d1f5e825000440f97b06800044d866d414d8916413b59c1d5ed7e,
0x38250a44cdfa4190c7bd98675f17c8050452a094cb1344f2b85a0140049d7e040350758259d09,
0x14d087c8a47e9ef7c462000980fd5b58d1714c59250a409462001081a5825f81016400360ec20053,
0x18000690f26c88505765687462c2b3f999674fa66c3770c06029cc018004a86249d7a5f91f04182,
0x80a92d089080001ddeb7b1ed0a1ee130007bdf00280010da66a442018537c84c26c917eccb7bdf0,
0xa0002c4b4410484b994130007adec7b5ee1ecef3acb10f4280004c72c207adec7b4287b82000027,
0x1248a64c7463471064b2689be0a020724777adec7b5ee1ec8d150c2080000a027130894489c6512e,
0xf4c00a00014df2028cb7c4800dde97e9032d4982b8420cd5f59d2d12815615de6f5ae3f42b6659d,
0x280cdeb7a5ef7c5f22f47b50cd63643a0f4a35fcf575dce0e433001ec7b47b7b833000ef3ac81,
0xa223c87659c250c3d0019c67dd73e90d0e5937394140c4922512779cb09d942a530514472643a,
0x1414f58d64c13435d91a40054d5000d2800c00289e323c54001122243d13000665d80ad8b04c4a,
0x7c8032f5430cc001cd980e9060e800131f17c85450cbd4c0a6410480f43d000543e44800ca345054,
0x648a24943900073661d74183973903125de72c27308b4238f76e8270003d0e8337e906661f13d500,
0x2b9ae219762d4fd128fa1a5a20cc2809c392c11646c964951e78dba3e4200013027ca64d104121c2,
0x5e97d1482700108165776095c58c100d97b5f8aa248644cc3201820068952944257d6718da911815,
0x684f09caa0d8665e1820a0345f9db03c050001466d7d5041559c9b4ec280002b16d8b01c5f43c21,
0x4a91f134cb080000510919d2a47c7a2f09b2a08508000014dd18820250a47e9067bd9d7c5f214c11,
0x608360dcdd2f02e44c390012a49c2513cae32c5a0cc005e97e040440740f6096713ddb198dd08011,
0x13c1109c20000200cc110e41a13c430517760c340a0140001443c346082e0dc14000cb12c4f10c34,
0x2cc68608721589b2a0b521411000112bc5f1156342d1313ce32f07242582430b35ec2f0440006825,
0x6742b16d8b01dcd1d1cc2bc1400094291334199d050aa0ac5b62c07735cc080cb0452a0cd7e15c10,
0x2d4fd1a59b05106229931d18b0ac20094f2398e1204050007b50c8c3259a77d1e094002ecdf08000,
0x7c811420385dd82374100d97b5f86214c59571632a892068324cc64018952944218d67118ae21976,
0xd97e0440a7c8d536cf01f005000c83347c0dcb53f5365d58549c11001ef334ac01800015e87bdf1,
0x8a0685c2d4fd4d952068002c879154fd2d41a000d536cf01f01100005019fa291080e18237410,
0x7e8a4275080e182374100d859570117c80a320cd1f01a6745b01dcd7302a2d45c2c8fb625b74c806,
0x781b6e41a000a4275080e182374100d8595701a6745b01dcd7302a2d45c2c8fb625b75041100006,
0xb18b068002a85b01dcd7302a2d41a5e12110414285b92798e504723ed0b60414000105ed7e0bd63,
0x199781841a13c3e1697b6acb603c5e7641100021578fd0691f4857d768ab04c3162c1a0019063874,
0x84005053b2441a000c63480a7c8140007c045fa419ef674e57c4cf7c9f37d5f77e0384309405036,
0x2a82100178084252ac930556706a0061c150001d0557b054004844159d9b06825000fd4d98766d21,
0x29015000cf3780a7c828000273ec2527825001895041a59db707827000fe3ed8b2a0740940016c5d,
0x1c0065de0434210218b01c13035d9020007bdfa290b27fcf60ac003f5366242a00182055ef421fa,
0x7110d7641302d8b0140066d1f254083f8868018b59cb56a4131d06e765d543419710080019d01c21,
0xf82a09c257302b01c0d418a4274b2420385dcdd0d85958c920c864021445041a59cb56a46e75419,
0x8c055000e36806000015214f5580408c1f428125c540351744dd8f4d4050181404428054105ed7e,
0x4e967079636d9230200026890440ca35de8795e94bde67a9e71e0771d47607007000015214f55804,
0x5984e4e8227a1e57a570799ea471e71e0751d81767d05091b66a81e06d196e40b000d7369105c49a,
0x1023014065ed7e0200b26910329e8795e94159f799ea79c781d4760080705d66020004b15b57d62,
0x1d4760080905d661dc0200110329e8795e94159f799ea79c781d4760080705d6601c000054853d56,
0x29da44300c75c020009a2412f01d7d008ca3304e59d0e10097008007a1e57a50567de67a90179c78,
0x20105e0024b15b57d625984e4e8227a1e57a570799ea471e71e1b21d4760781605d9867db34151d,
0x66c3f0ec435e80b000ba1c981254a52b8633ecfa318090013c4d58a01c000054853d560102301406,
0x18d24684090009826c720340032cd8029f202c00208412d40944555654fa02cc63f4fe6300900035,
0x5040e04482104b54f58d0f1da4383b2e4090002802c350440026ca82e88503800024281180b0d40d,
0x5009000110d50b180141f8292d4ee7c80a73d172616a47cfd631da0c013000cd36c0a7c81200009,
0x294ae18c651d18b7643003800048c87d9f5030006619c75c18031c66a0090481303858254a50a463,
0x4e95f59c1e0741658dac6ad23344072a809405ef7c4507c9f303046038110d4823a8090000e03472,
0x974e967074416b0b90ec0e000015214f5580408c0501808041786080235cda5c4a7269204750c,
0x770989f29847050002080e0380053d56010050180804178008d7368091ac4059cd14e80724013,
0xc03000b80801730c182347f391432319e05c003819a50c18000151fce43707d05c003a4d61f415,
0x1940f674d16bd95644071452d281c74310575dd605c142f41500cf33b47f00c0050c8c1f5e13d500,
0x5cc0e0a00b044460352400d46218ae65509004002e50916034640a85c86f1598a18cfd721db3e064,
0x5580408c0501808041786080235cda025105f50e04dad25cad4e95f59c1e07416571636b1ab4745e,
0x4912a4d89301c000102301406008da0240101ca000d054059f00c007bdf1031f27cc03000015214f,
0x41200c0a7c4c84159f71d010b4a07453c628070fd1f018000080100df2355f37d003000c8745dc,
0x18cf4851f254b92b886004005214f5580408c0501808008d7368094417d4381325d3a59c1e07563,
0x14f5580408c05020105e00235cda025105f50e04c972b53a59c1d0041200c0a7c4c8415c70b5d1
]

private def chunks_9 : List Nat := List.flatten [ch_9_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_9_ok :
    checkRef 4 10 1023 31 297 65 0x2dde00000000000bac0000000000005800000000000000000000000000000000041040000100005000040000000000000010000004000000001200200000002800000000000000000000000800000000000010000000200010000020000000000000021030000000000028800000024092000000000000000000000000000001000000001000000001000000000000000040000000001000100000080000010000600000000002000020000000000000000000000110000300001010000000000000000000001000100000000000010001101000010000088080021080000000248000000000050014974c000000aa0000000000015010c60c00000000003000030029f64694008200011030400000000003800180002eb34b8c080312077407780105005107e767273680000000007776523b580040004046666663278000000011515560000111000000051451421451c10877777667576424404460020a20a00008a2000080000003bbb8bbbbb33000000000000000000000000000000000040000000000000080000000000080000001000040000000100000000001000000000000140000105086185147e01111511001801811998900100008090951115800008000000684140010000840400011101001191494111810100180018010081181140446e0601df7c1a6880ea100f
      ((0, Nat.shiftLeft 1 130) :: F_1) chunks_9 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 126 (fun hT_126_0 => (split_var 131 (fun hT_131_0 => checkRef_sound leaf_0_ok a hT_131_0) (fun hF_131_1 => checkRef_sound leaf_1_ok a hF_131_1) hT_126_0)) (fun hF_126_2 => checkRef_sound leaf_2_ok a hF_126_2) hT_132_0)) (fun hF_132_3 => (split_var 133 (fun hT_133_3 => (split_var 130 (fun hT_130_3 => checkRef_sound leaf_3_ok a hT_130_3) (fun hF_130_4 => checkRef_sound leaf_4_ok a hF_130_4) hT_133_3)) (fun hF_133_5 => checkRef_sound leaf_5_ok a hF_133_5) hF_132_3)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  (split_var 130 (fun hT_130_6 => (split_var 126 (fun hT_126_6 => (split_var 122 (fun hT_122_6 => checkRef_sound leaf_6_ok a hT_122_6) (fun hF_122_7 => checkRef_sound leaf_7_ok a hF_122_7) hT_126_6)) (fun hF_126_8 => checkRef_sound leaf_8_ok a hF_126_8) hT_130_6)) (fun hF_130_9 => checkRef_sound leaf_9_ok a hF_130_9) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
