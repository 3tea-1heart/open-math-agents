import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 13, 26, 81, 38), [(129, true), (126, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x1b99a42460350d751c9d73a940016a601e4a4c00729cc0de92001db86948518d05125a18c663fe91,
0x545c7d8dc176960025996866a5400619be055cb265d85203e198df969468621925840349005623e,
0x8408907dd8349000f9588f86e66909180d435d47275ce224006f618698977dcdc232970018371dca,
0xa593c625cba5cdf314d3521d861dbe272970014686440a5c897dc8c220dc84897a5c006988d741d3,
0xf0d6415120f9536363e560f32a957735b867699000e24294876d7da60005ee915f57e38694a5544,
0x66cad4029c0007349d4b139d5a6c00698896f4890013c4f983699bfa4a9a002985f9db86a9152009,
0x370fc4555854d8d8f9c466cad40089001480f8df51a19100897dc347da9b370fc4555854d8d8f9c4,
0xa5e915f57e38695a5144a698971dcba71d8224df314d361dbe270890014686440225f70d1f6a6c17,
0xa640037cc534d48761876f89ca5c004e12769a878419fa5000579989e9c170de92799e56e93a657b,
0xa71ad14ddc8f05b74079a700037226209a77729c0029a72a485a9624a69b001835a536a6800a1d30,
0x60dca58648a70df40cd352090761d0689d51744b08da47da9c001468661352da2490d258da41a253,
0x500a2a84001003f0e8daa80006b69d9d29f000490d9d0a780052090549d092449a74004a536591e1,
0x4c00762492642a0c1e17de4a8f22e04da405a378f8d2586a09f27da858c2e5b02d9e204c004c537,
0x4c0069daa74e120841319868928d20c452595c159a5789e26060140a830095be79a379600d0423e,
0x5fa9b386955129c5a980721ca7ad830d12a7ce050e29ea7cdc34d465421984d4b688139d14854a49,
0x4dd404d0a5a7000630b82de44a7000a60ca3897a219d05214d491529264e125624a6260017ba457d,
0x689cf69df677834059f30269c0f29f2e0b7350e03f8aaa8000448f354caa29e0e734c36a29f0029c,
0xd24b61038816a0001294d964785857314f5864b4902d526559302459e2e901a40947d6f8d230986,
0x5a9ca04c00389055f97aa46a20022662d7e76e1aa4615520665197a35944a816a601c872a4a7ac31,
0x89a1686a529967e1069813a82a2521d876d7d378e1689d27554d08dbe69124619529241b7d969,
0xa803b8c408041f479437706a3674b2782a4000da6e15da8c00338d12caa0000b72d8ce344f12c889,
0x729cc20a6908089a8631459425f0602750d78a4668c8200153636a41803a42e312c8a90ecc08c400,
0x510de430ca365a2749d569e1b84d4d08dbe691464918661cdb34d5277e08586490912906d6960166,
0x82520e23597e5121a518ff689d5690db8c54f585332080091e4d599624a631001d876e595f57e,
0x24654d8da803b8b2a4a8dc18b828918002c8af352a400116508f15f041275457d10d0dc9471a46,
0x73dd586e13690250714636e0859a51510d034d48225d876ea15fa4650c604590b634b27120f26082,
0x56ddab014001f48c4920453c53786410a0890017a20a9a71dca7324862588589294cd84379a2,
0x86a15521461e105340df3fda273dd56902582024224c2438848f5b74a98560dcc2080053c52785b7,
0x4aaa00017d5f97c45a46001db86948519133fc3d66e3e22400a1686a659f841a6208e13558a5f5db,
0x67a08a940076e1a225485183a560d037cd536d7a56dac679c3969ea0fc181b5c872d14621f86dc5c,
0xf4dd380619680c189e971072a98005f57e378e14319b5e95b521d87a5ea96418021cb8fa3f62017,
0x6e2a3560db3e19e70d5d6e0008fa3f0f4d47815a675e9a8ea3000aa55ea66e000015b8014008fa3f,
0xa5294000826627a27aa576e1a52146340ff37d4466db8a808944d58354f85e865968820015363405,
0x6627a27aa576e1a521463fcdf3419b62d446e089560d536d5b6b19e70dea4f81872d8820800a1686,
0x5e95b6b19e1a1c37aa19061c872d46620df341f862d441b53e9683f029b8451b71712a2240020a94,
0x6f81572dce276a5002a32754273989a940072e08056a30020583891838005183b445b800158360db,
0x55be83d86a98006e219868685f57e389165ec411a9ea435001a46e1c19a70e5a510603d947a9586,
0x4019d2d5bb7355d569e9a9c008661a03c405f5ea4350056d5a66909a989d72ea3055be61aa7001ce,
0x5f8b5511029565a6297a5ed08aa13e49da66fd490de2b92c2daa4006dc5c4aaa8002a75183b37d01,
0x5750d6ed9a6adc6aa946028d05125a025ea061c8aa6a700219868671a8ddaa8005180a37cd04058b,
0x6786870e1957546029bb710d06ad4471a5a5e97b025087a818722a849d498d1a468d394e400a9dc3,
0xa9c004590254d8d1c19a6eea5001583617a56e597a80868c005203e2263e66ea554d8d27c05a9dac,
0x8b54d5304b5044b001cba8c156f986aa40070e3f66d0351a19a94411a9ea56e985ee59180da34470,
0x12c005354b74aad00186111be055c760d2a58c4b7704b001ad49d4b695d5ab00093e4e0c2ab00152,
0x56c0b426989657c1a46f181e0aa49da9953456abab04b5098971d834a963772ad49c907414c5067d,
0x146ab6191010d4549d1cd4249d8923090741f707da6841410019b40d468644003d0d401ea6686e,
0x418f100146506191010d4546927473ab2ab509dc625c758d834a941002973c5425149d864da100f1,
0x5ee59510f154d8d0155a419092746083cd41aa19518df34cb21100045a4618141a5cf1508052755a,
0x5e97b420410017d105f4104006627a9ec9e4e5d876d7d5f9a3a9d9e12e3e110176fa08059e956e98,
0x76e1552065090d08b9440c65a92d7a615094f18412c002753d2444176d4837cd02ccaa510d41965a,
0x691d5851a21a1db5f57e40c4b0015d70441734e012cdf31548219d874ca9260c34f5a81040062d7e,
0x821fb095d55ea1468a5a10100189390022637cc55ed48219d09654d5112434d5277e9d585293c400,
0x57441104006198a6f819095d57d1a2255014e4004e4410915a8b9fb0c57a8c64b53d854a841002a3,
0x83c00374c3215d01ea0f3449829dde309ad68c007062e6dc314aa4b6154c00065188dd338aa50400,
0x9f1379f5419697a5ed082cd7483d4c721f8aa041000245301882c789002568d4c00061735a8685cf,
0x2320e5300012cf136d390018b5f9db86a15521463404b510db4e44110400711bb675ab4dcb300041,
0x7f15a424698388813dd393e4e0a4410027c4dea19f67e28a7f68c005744070500a48ad2b29a43909,
0x9f92a4cca59fd34a0281530002cc418997b4e5468661a84c0f5f5a252df4491a35754c70468a4a9a,
0xa94ac8fcd755e0e001a412dd5851a21a1db5f57e1aa2640aa55ecac8fe5935c3a68c009f13768e7d,
0x83de191c3159a4b4d9851040053d614ce0f001d5851a22ed012ec0051a1986a135f57e1a9a289902,
0x1fdc8492a8129498f47f0015363405105c35315d711a336e0e3c57e76e15520d0510bb095be61a08,
0xd5d03c400435141fd3951a198697d1a9162ec005f9db86948518d05120f78647599366145992c31,
0x8661a84d7d52d16490691a95096915511ad23053905614a566a75dc58e4893d835a5659ce7181049,
0x1243574041000db2ecf15f87f76e1a521463414483e4759936615cc60d085ea312ec00899395ed46,
0x4917d5f95045a261a97b9654418110368fb1a5ad14c8c905614a566a75dc58e48aadc860e9a9c604,
0x14c8c905614a58059a9d7716392183a6a718129e125d07ac352ec00104bb6904b7561452c68761db,
0x729cc922536216358929125d00d5c17e0168b5520a8308a63c070b1000b62ecfb6d4b1780b1001ad,
0x77163595e19224f585834a58059a712f69e125d04d5eb0d5c10fcbd001a41a1d8965442c4d8a69c7,
0x2f46a2f40052152761df9264e5844f4a580a7849741eb8b4357041672e047e1883c4003d8a83b9a7,
0x318cb2d86a788c36ada1495d11019a5c95a8fdfc021a3000f65c0a6015d46f0cb529ab745a3000fb,
0x968052e069751bc3b94a69e7d745dc9f1a858d650fdc384a488b80fa68217f2a92f40068cb82a259,
0x84d7d52d24540b136cf12f54483ddf90631934530a9d313d0e22a042c4002ecdc68cbd2d97029a59,
0x76e1a520b85184b340fe36d4483d451fe47015665c136351857317260d082c400899395ed468661a,
0x83e475993659c7f899395ee59520b8771e0339b31fc005f87f615db730b860cd4421721fc002c57e,
0x2264e57b51a1986a1352d24540bb370bd2a0f130cd11a8bb000ac2b4d73c400338d42b0bd00144,
0x7324894d8858d624a44974035705f805a2d548300aa298f01c04c005c07f2ed7e76e1a521463407f,
0x20844a1686a529967e1069841630b154c051fcd836d7a6904b7561452c68761db4917e89a9a71dca,
0x5f5db719ea52068061c872cdf62546865783a48a172174f2925a444000cc3e19e70d5d104005dc13,
0x18440003e761db05dbe5f411325e956c4b000cc31c41679c356d578fd5d66dc46ece8311ab65d8a,
0x8f957018fa7a4af56cf31fc001115ea55c35119e3f0d266c4b8f9573eaa4100af37cf35195b865e9,
0x5759b711bb3a1ab718825e0a7864d051844000e43a5462289385c820015ea569170d44678fc3499b,
0x8fd5d66dc46ece8311ab5f5db71948358e229c822c4005ec445f9db5203e1fccc1059e1a1c355e3f,
0x7a619185395a1c911cbb6f8c30409d955a3001ca7316a6153c4e40011c426f8bb000cc1059e70d57,
0x3e99d101bb781a376d7d5f8c93897a2ca953f1441100052066358e25118ba557a324f339d8a56978,
0xa91a8000e2521d8965443648e7414d4905254a2e9241a089c82c400110b1579c312d9e3499b8f957,
0x3dd0c5117d76e5aa44070e63e3a957674f56ec652c400521d8965443f1a855e3e05c116f9a8000fa,
0x1059e55e3f11000579c170de9678b15f9dba454801c393de3e3a94455d9d968f56ec652c4002c5a8,
0x6b19e70d5b8fd5d66dbb3a0c465d8a5f5db7a93e5201872d8b624e22c400110cf3559b5e95b2c4cc,
0x2c55e70d9e3499b8f84b3557a56de96a1443dd4876017045be6cc0096a5918c07036196a000330c7,
0x10400969443dcd0359461fe195f57e5e0ef1fc0076d7d5f8c93bd7a5e25986544518fc37cb283800,
0x51219341461fc005e97b41444000446cd571055e70d9e3e99d101bb7820e5203d1947f5e97b355a3,
0x1fd48761db05dbe5f411325e956c7f000441fddb5f57e4307f0000d0f47f7a55b569041fc006a007,
0x3288a1718985d3ca4969104005180a3425a5120e000ff3f54619c5f865b30015e70d9e3059b8f84b,
0x2c59e70d7a56e3f5759b711bb3a0c4669ab65d8a5f5db719ea52018721cb6cc6883a195e0823a4e4,
0x7c87f5e219518d0510a73e20f8c47f000823a4e48988a51a9a85e921fc009e89e27c415607f330c7,
0x3005e1fc005307f575f927e195e0393a4e438cad1fc00518df341415125a27c00711bb3a1ab65dc6,
0x3f4e317cb1001725c0d7350ad17cd130cb427c001a07f5c8b8380d42d1c427e195e0e9390ba2b65a,
0x6b1a47557a4e1a23117d1fccf3fd46869783a49f530b12b5c46ecb36ad9a71a3f20957328f11fc00,
0x3b08c7cd5a3950417cf1000c433cff5f6912c49f414ac3950417cb10029b3594483e3127c00330c7,
0x755a969138530f1a6ce235aa25f9445e25a3b0c818cba859c41f4bf491c66dcb1000c94157da4578,
0x3c400a5544340d6a6cc95f6915e0ba394ac38cc0689d52bda43b0ba0005f178bd2e800110b1689cf,
0x6b138530598c1573ccf018459001a273dd56a5a44e1ff53034a7df3569b3001644a56a611c892c31,
0x2c4662e97a5ecc9388d639d8a5f58b4e5445e21a3c5e19294f83d6a4a924615815264b0b64c6ccc1,
0x17c59000c95f4b15e0e73b17b2bcc635c5e5c295354af002918697b110b7388d62e0ce374aa2c400,
0x5f57e310c9389a27557aa6da4330590007f16573711bb6d4c12bd7aa6d72388d6318d75f8aa2c4e0,
0x54d8d01441a1686a6459521db5f4c4325a2749d55e94d6912433152939624a56a5a5ca10400165db,
0x5799b70d167a460441588f81105dbe2bc00a16864a699589a274a4e535524907f0016a5a5ca16400,
0x1fccc6b0af49a7a2799b679168fc60561101fc00689a4754af000592be85a6c7f3887f0027a2795b,
0x5188a85d53000ef37d7851a1a2e8005f57e3bd0c37d781a146864b1001d876d7d5f8c43257a96544,
0x518d05125a0fce83e06b225eaa801872d3e620890017843ce90e5ea06076721cb6213e7e093aa0d0,
0x70e3f560b1224e237cba5198a8697843ce90e5ea061c872df86253e1713c5a584730ba0018b54e1a,
0x388d6688af7564f53cec18d248587d5c0009e89e56d5e43de90e570000cc6b0af49a7a2795b66d9e,
0x5f90c38a955118d9e89e66c3e45a3e18158440ba00285a6d8d002915e170a16864a69ba6564589e1,
0x8fa1a56146184fe51c0555cfa674406eda35f800a457843c5f44e955105e3d9700017a2e8595c17d,
0xd02d809f3931a70256777811a703ca7cb82dcfe2dc009e89e66d5e70d9e5c17b1111239c3e5e578,
0x92a4b1982d35669599a30017b110e2358e71998b4e54483d4f5e24a4aa1a5a981615467b5ff7d64b,
0x78699688af73da94e0b7a457839cec6b48c7ddf3625a360c5d7296a7d9f0054b70013c4a96a6114f,
0x5cd3932cee2d05e001614a56a6116692a4b2e42d930b6788da6d4ba000ba31cc96297d5fa85a18f1,
0x17a7a2785e002853c538499e1691d552d2453cba35466a54b892a4f3d96a13c5e50d367dc0560d89,
0x8694952e401290744911184440018c2e0fe51461015075cd070015e679c32d000a45705e18c39ce4,
0x779aa178002d2853c526785a4754445e98d27cd633d44a54440005e5ec44358e71994f5e24a4a924,
0x3f8005a5847309f0018c2e0fe51462711bb6d482000e43208252df84914f541df786410c1650a9d3,
0x17800508fe9e99e56dc354e1a6e23f5608922400a1526501a47545e5e181869ed7d546109113a062,
0x27a27889000e23598b5113e4f25a2245e9e89e17800a15264a5a47556217a4d5e20f868cf51882,
0x3f8df51a1a5e0e943c397a818721cb7e1894f93c170130018b4f183615cc3f800a1529a69629209e,
0xc046d9b9a3e90a0a7763a839e0131047f520b7304c46b0b16284431d7a27c5e27a7a6795b225c3,
0x8fd580e8f817800605e37d4423a03f115f8a485c6fe6669c44000e943c5c0e5f87a8181040000402,
0x69d9949d4b681d586c2527800940310ca4f8dc0a1fc003a50f159e10e61a88d639424f0b43f02a54,
0x335ad9980c0fc0a8f9583e4f859c3a94507002077e042172926fce869c3f998b700198601e32c400,
0x52c39460e813cad115e8300c34f494490005dd98869e97a818721cb6252048983731e36158188d6b,
0x3901ce82b43f38e5a66c068f927001204898371dca7305c921885ad857e1dc37e23061aa73dea,
0x93c390fce81fc003a52462d8971dcb37d830611e7a85649e1a88d6393c0c0fc0a3a23e1ad583e124,
0x995a76fe030dd2a0011a484af628c42780062d8961dc772dbd6f8df60c9e479dc541639407f0c61a,
0x80c37518003a0f81ad44001391113e0016960dfe4a9f54e445108e84f0004f53b295390018a62200,
0x5103f519a77696b9b4f958d67211189825c5254837d4b73dd28b01a0a23d068002194d74148001bf,
0x761451a21954c0065d922a5bc2a4000f83d3d53e001224f1c7729cc921886153e6409f3119b8fd58,
0x114a9969c08a80651618068006298871cc460d9b38a3f561445743f1165a0183a2a5c0558f53389b,
0x4a587589224f248068006795b0698b61dbe54df55a49f71e48311890bd9b38a378fc2e561445743f,
0x54d97215ba339450b8007022a515530015253ddf4f000499292bc9f310a90001a498af3118a27df5,
0x521180b8006409f3119b8fd585115d0fc45969424f4060e987625be440e20be370ba184f118535d0,
0x4f11854c0076a6d5ac44001c7729cc92185519622a59e56c2e7d587489a7111da5096b654d93893c,
0x92cd90c5e14f026461496823084158510060fe5a54c0066e3f561440fe5a0184469dad6d21034da0,
0x786034605c53cd90b8006795354c00615968017800045108e85c00054cc45f5969b9a76fe035185c,
0x339d752953001224a92a0002e5a5837f9f561d225c1425e0e254d264a4af588c45f66e941a76c431,
0x725970680054d624e9703d4ce26dd8514688653a00147545d88b4165c00093c319425b5f03076147,
0x5a5832bdfe801266159e66ce28fd585115d0fc45968060e92a61d916f916440834f118535d24e9c0,
0x6558858a783a4ef2a56b5f5db56e7a88dea105271040062cca60d8971c2e001810682e6298871cc4,
0x499ac6c8ec1040049da234927001da5ad639812a00068691d552d1858dda875ad49c00330c76b09e,
0x324e7659270018371dca73248614c51056a5792959162784c95858a3551f5f5db1992a6b5aa73d27,
0x74d4b4615054c71a328da39194712c291530023f8dd585102a0fe369693e0e953001b4658c44e800,
0x14b73e2c2282780de8160953b4eb250270024b0c64a0fce80e61a02a3f561445c0006b4c26a9cf,
0xa82700265769885adfe5c17d3119b8fd585103f1164a4f53b4e56546027308956fde81605a39827,
0x594e600162475299e15b9e95e7a8cc6b19e09dad54dd876cc20597d6a9cf74cc452d9b461508da37,
0x844e60015b9e99e7a8e693c3f3a0393ae3f66c0a3121a5f4e600158510eb0003196c307615376a5e,
0x14c246a63c499a4095f64f400331ac27a78398a97c5266597d2bda4754e492d4b0c4804623c15424,
0x49d6909ce6579297c5647858a65a4f5851f5f5db198cf18d3d3b1ac2bd2609c006b45d2565e84617,
0x67a7a31d9556ce97a85654de1179dd4916326a509742d26800324ef654e60002e48841328c8615cc,
0x6d0ec5c0006101d7d92c001ac6912647000a328d464004651c4b0a42900031d95a68e9119530015e,
0x399c772d4b73dd562953470c16a5215f4f17854f5c1dd991844a5615b8fc1392c7da110e153001a5,
0x18a819696569a47d291197d5e9db591627865093d4f5842d198dc974f7271700002e328c547989,
0x1703893cab4d934c561344e15e3c5c000625c75c0c95a595a6929119647854f3704e120578bd70,
0x4a4e2591e15493cab54d74961364d38b5a213857271d81d2878f00ca184aa11362c0d55897a93d7b,
0x59589f5634968499200285a198e0017a18e4f63400721cb5a9f5629883257e00170721cb5a989,
0x6057e649a27494d3898960dc75ec0049923a1da9591e15858ea1192324d56297d76c667d64a5a992,
0x4f1c872d6a625293656133cf22c170001f51656a611ca819eb92c340c9f38bc1568c00330c15ed1e,
0x52caf37cc45358a5f5db5c0c781d7a27ca97d562606504783154a4f8b40c54c003c5e168d8147970,
0x37e48311875a58a5f6077d650604317851e8b9614f04d3c8d9655700015361dbe5edac4709e75526,
0x61dbe5344d68d81479524f22d34cd91d5894e2066557b000cc31dac4709e7557a2a52652d622bcc5,
0x8526849a9084006291f5e98d5f6168465068854499a3000c1311ac4709e7558a5f54b3c4c537e2e,
0x60592000594a56268c21a111fa16866444ca64210017a6364f085d253422760e21999543021001a2,
0x1644a523165a273cc96a58a3c5215f5b30022e13424084c962a06624ca388d9535d24f1a247992,
0x7862e6484d0902161cc9328c53358a625c752dcf749d56a4224704e485f79757d0d02d92df66117b,
0x535d05857e064150d5817a91e53d5234cd98b6491d40d01d36865912c11f354cf5898d2c0005edb3,
0x6f5a65c000328e261dbd535d2699a24993600153705c35c17b721cb5a9894a4ca38964785876faad,
0x6f987619215de1318d7b590564a4cd5a9a598d360024a5a9297d8347dd8d5897b0014b688c549987,
0x47a85a1a89a217b001f748589329934297d3c57000136625c772d834797073dd56a51c4999f86c25,
0x648005912948c595a9807299f7ac345eda65c18a645866f90352dd586c255c0006f61061d770ba84,
0x52cc564d035f6151ec25901491e0f26d4007561b095b40018a645866f5be40da652dd54982567e1b,
0x1264859f5ddb56f9870b8ca3151e625cb52dd55421b84d1c8b02434a2e5840a4a64a5a9b5001b4,
0x61d6177de10b8ca3151e625cb52d500c21b8ea5d08170001365c1e1649b5699ac3496148d9f5ed36,
0x4e1b500031158cd695dc58e5b0c25d0823a5854f4a56959a71124e15f52c92d7b001a66b1bd5ecdb,
0x6f94d4720861ce237cdb0b98971d1e5422c5ede15854f4a569599b59c4493857d4b2646d400671b1,
0x585df8ec2a4e000348cf1a1c0001806109f92cd80c8788bc191200d798d38c86c6e000749d586db4,
0x841500c23a9741e6e00067d70485776d54b314df61d936f94d7413840d7d76e15096146e12970078,
0x649382c0006d1be619b5485b50012648e87699ac6f58e36d87a116177de10b8ca315774798972d4b,
0x5c21b6d1be61d86485f75ede15a5614a570000c537d876f5484e0004891b62cb04d9b867d706d5a2,
0x62d38ab54b73dd2754e247189221c772d83479505c13654cc16a5b38b824130217dc21000cc36d9f,
0x771295ad366298832536001214d9817f57a58a484d800398cd5f45d7d9f009415859f35898d4d800,
0x5ec00015d4515700027c90a7e6c27f6f1e058153001cf749d55351c388df3048860dc7729aa6cd6a,
0x854078c81001a5a9317a59e255ece50e54053192000e33946139400630b854c395c17355cc633861,
0x5f5db7c8909e0f1784d34f1499007b649292a5845a9cc809eb0d1360016133c669284a981b1665a0,
0x38983729cc5a81d7d992001366b0c1689a973d360013652da2314df304c460548535bd7411c27a77,
0x64d486f610619774bd920013667d9252cc537d93521bd841865dd2f4d800749d586db46f94d47186,
0x140531400019f64aad52dd2754e286db46f91c60dcc618db0752c7d9905990c970496d400314df,
0x6c5996824f5842d09949840cf8c00701a4c59e2538d8c2e1535c17255cd44d80050039510e3188e3,
0x6b11c278af756775e8a99e0c452d6227d7d76cc537e48941815214d6fdd060ded80c909b82b784d3,
0xade101e5e34e4f5842d09999524cf7023001a4c59e2438d8c2e1535c17255cd4530004d9b5330c7,
0x69d996b5bf80c870ae3093c0693167890e32098c2e1415c172318d429c8200148535bf80e1015495,
0x5897d659db39250604807f9ed209a076a5e5acd95254f8ec820014c358ff524688ee145842d53e5e,
0x33c6692a605ace3000d63fd4953c669024a9804a38c00330c76b11c278af756775e8a95a6783114b,
0x8f13383e3033dc0018799329559d7a8917b395400e42c001da38d486fdf215495098d3526301b20f,
0x38c00310c16591c279d59de785f5db52e4b3c5e13902d38da7681ad6fdf2840d31542c0999901d49,
0x5805f000c632cab5c867750ab001400e43f318cb20467830f544d543900019a959297a5aa027fc34,
0x8413383c878c01001a4c59e1f38cd51657a801ff9687b8b8e4630b92ac3917e7c9f67e6c27f6f1e0,
0x17c00800c95a4e4000e369c5f7c85f001da2ad0519a4a9816b38c001657a4a65e588ab001a7665bf,
0x628c91658872df1130188b940002779e05f39cec2adad17c00604e45f5db38da7681ad6f61b6d05f,
0x47d9017c002082c6b0c1689a973c2c0002c2bda26cdd27854d3594953d404845f659b1324ab0b000,
0x8bc320bc7e96d40001805a9c87ac4c174d340549472405000064db1321da5d482001bd841865dd2f,
0x5f5497c40f70e340600e04808955410018a619be6d14b688de501297c5647841970d61061cb3491c,
0x8514b308d369d48524ff9029e1a079742499b02a02e2f530004a564785613491c7561452dc076cf2,
0x12549769540c64b95d7d0c205960878c010049e6504007864a8ba0f1980a760165663e55000471d5,
0xa0c88b1a70266d53000505805a969721eb174347cd4c404d2ab54b73dd2598d6415b484dbe6a879,
0x4a5647864a53d5476a605ac82001a76a8c2550006016a5a5c87ae4a090340c5f392d7d814878f493,
0x2bd625ea14700cf76e4e5f47e7c62f03d4000082501215dd41689cf749d586e135347d18cd65254c,
0x7c16b421625ea5e994536223b7d87d066157d17d50400471d58ed4b1f82a740ff534ff000db3611c,
0x769495acd950400439015ad4b73dda55172001ad7694150400721ef0c41892df15f54c0005d25601,
0x77de1531412bda273dd586c7d439545adda504005051c3fdd55254b358d35349074141001726b541,
0x175da7ad6b5c8004a5414858a619be7c5b4065c352c18721cb621085adda69dad309410017750161,
0x920f8b95f5ec00358d3ab5330028448685a19866fa886d14b688d34054983ddf3fd33a24ff001ad,
0x8400505805a4d8421723fd774cd7b769a7551cf3094b3fc005adc87ac34810938157d92e150c5e1,
0x2e61d91605937d42c0002148136615cc60c2c67c5f698823fd93641966c4c87c5da5adc87bc18,
0x7cdfb1188c33536001904a56e0b1da6b482308ff67d77870ff000c74e995328ff0018164d997b482,
0xff4818b4d8cc31dac2bca9654c45b8ca5f5876f5dd69cff0019f5dd938421c329a66555c625cb,
0xb0004818b61dbd6f9a74d96e4a4593257d612644d800771dd4f17d310c9689d565425366282b936,
0x1e02c000825d56e3212965590325965f58499082001da62cca774e65f48200136640824a42c5b9da,
0x5dd938421c69975320cd6555c231f30b0000b0826b4cd308ae5d53a310c15f5db4721e8747b70240,
0xcc360d5eb3fc007cc34230cd57d6570e2e0904c8557d7f01903e14471f65a9807ac82000ff0b19f,
0x4dca245910180b90018c2e5536c1516ecb9001db8686618ccf4d80057dc1229cf74da2238cf19a62,
0x6f9527a9f47c411988380cdeb0d5c12e43f100da32c6050d97109cd6e9c95a13a0027c9f67e9fcb9,
0x16529591e193d4f584ff334534d97d4e9a218e134e800348cf47295199d88522f8f24e089d003c48,
0x6dc2435a1b8548e741a25f47937941000ca3155c58d3a60dca9216a5e9ee4e8004818971dcb2097a,
0x44176f8790023e2e43a100d1368fb2b4b9001835adca5b80062d20615cc60cc857d655adc17222e,
0x57d65705c37862e7a5b75b920625c772c820917a1661593d295f561378d2a54661e5d84724e850b9,
0x595c170de1229d3064863895c58dfc5e85993d293fd6120800504ca3153a571636b554671cf335a2,
0x1e1c02080040c822e5291656a601ca429eb570347cc82001647854f584dc348531211c8bcb90015f,
0x5f4f1855e11ed4f8b95f364dc5716360c8c921f35e8fb0012061dbe6d1a22097d76e151ec2590214,
0x219d32293a00082604ff3893c219d33655f5adc17ac8a174d3208005716360dca9216a5e9ee3fc00,
0x4c4a245512190640018c6c0b87817b000b61814382d410003d0f0d4380603500057d72705b7358d3,
0x19a587ce6d0821b68864541014706885064002418d42a026398640d70dc01a0183527c9f5415ed37,
0x2098b481813ecff615cc4e8d959d4f2115977de191e30591291656a720e17ac300c5d8a785d0d24b,
0x359eb239d31748a34c82000d9420c84f17a69ce29b585731697c40e70c0f1de144391c1e4001e5a7,
0x62129589401e0797c6500c5f80a639031c3034778510e470790017d1e2151e00057d6b705ef6dd80,
0x61dbe3655f705c32284834c7900082365083214f4f084565df7857a69ce28c26d9b18b615cc99569,
0x15f595c170de17ee2e5a4244a5ef855615f4db5011c0de147d00f208001e52062ce23293c219d3,
0x5a5293ecf9585df90552540df4300053d3c904df540fb000dc4394f4f1df7851c43030762141a0d4,
0x7cd66232563714f1900062d8971dcb2090c3710e3514f5651c2bd7d76e2b850787007800053231f3,
0x19000229c11c4748d879000d93718971c531210c8dc6f1e00019079571631e12060d6e9217a7b8d8,
0x871a77698b61dbe775dc6d17d5493c219d368903379501e4d937078625c7271d82e5831992998d6a,
0x305a26a5cf2e4005ea5093c2d19a5d33cf72bda268dd52712c20800481da3fc780019f5de1069864,
0x2893a0016a59a4a33c6643000610374a64a5846633cd4001ad231dd991f758d842a56120882001ac
]

private def ch_0_1 : List Nat := [
0x16a7f8254e16800630b85c15355d10000f02e0bd3d8f0001103ccf02b0f00027c9f67e5ee7f44137,
0x288503d8a20003a2d9374c4a2141132d8004a56133c6693d7a7ce06044f0440e51ae7c4dd349f67e,
0x81a4a9301119a3633d612d8a2630ba16800288e51954735cda2cd9d60a722880044cbd394004dd31,
0x208dc34c4625dc170d508b88a74c7b8488e8461e3515c58e6492de96702d09a5d8e022168595a90c,
0x34c5a0018971dcb60c5a2bda273dd51edf75a5295896168cfc0952c6b664168002308834c7b000c1,
0x8584870df0039f47c438168006297d76cf17854f168e2328d961dbd6f88669dd37755f705c322848,
0x721883293d614775f5f12080062c5a3bcc4325876f8af689b3755e15e8590954f4a5625858d93cfc,
0x7ad720d0d380950219d31e48200164584f45e85958a4f9386633caf634fc6b572175da995817c16b,
0x729ad5a8d34a5aa73d64785a2584c4304cf5f5db4706887482000d63655277c824a4595a9ca39d81,
0x238907061d57ca2001df786410c5f80a02974c820005a4808253de16ccc45f4f116800208783fd83,
0x44b60e943441378286219491374210013a2ccb8195442d8002f4f62cc0005c116f811001521e5d3,
0x3c8f933dc0540a2359833f920625cb976541183125dc18b9f97be4f2282408a12844260de6467238,
0x460a4a3919a16849de780b0642e45a330c7470af5e8a9311626297d27ddb922502022f2094f5842d,
0x35933535d02402c00183a49ec2307b73cd352c5a00152358d0542410a85374cdc2287b7b02c00021,
0x7b15c58de869a5b150c95ea4f9386618800358d9240d33f0ae16800330db699bf585df0b11e4605a,
0x78561349a973dd31686252cd034c900b000460a33f1304adad2408c1e0f762d8972c51235c177018,
0x5851e460d260dc7729cc6a5cf74d895a98552cc537d48605bf16c38971ff59c5f769a0188000b164,
0x1e00062d2060d85730650013c4791860dc7732ad535d0625856485b315a0971da59c64001647854f,
0x1ec00188cc36da66fd6177c64194df1e0a33ec2a14dd34388a221ec188004791860d4b73e92221ec,
0x785712563a59028439ec5ac34531eb6007b000a35414f4f1df78641389640a85374d8b439aa595da,
0x6810e768935adec7ac34200001ed1e462875254bab5cf638e26a5aaa118b615cc304d2769a66fd61,
0x1508264d905e091001a069dbf17ce45f45492c54000e32ae5f3545120800331a66fc5f254c260593,
0x1448d7062d9240c92a605ac51000e262d8573080591e1584d26a5d3244c8309ad768825d48200181,
0x7850e68029769ec5adca7ac3414400591e1584516805f2443873054144007adff5a891001da2acd5,
0x5949370476769e6664210011e4628763a842094d7405b240c2604866f5bf61c51330db64c5f585df,
0xa4013a2a8b2c021499236b02c1887b144a353d3c784e25918b33120699bf615cc254803090e4c181,
0x670748d851000d63894f6ddc16162b524a4a39191d9e6604c2540718d42c0000100803011b66e68f,
0x18800ab5502928e4647974c8e704741c636150006b5b24382c4f15234d33541aa74ca4239c1a3919,
0x7adec0d0740018b61cca1880014462358e262c957682c5c50e144004f1523645434c953298161d72,
0x699986f5bf560624812217c5146074358e2524878c051002ad535d0240c2605936810e7696b239ca,
0x1e4c252dcf6a88a705da5adc8061e67a98056e01810341ec006b45d5c9da6016b80479001ac330db,
0x84c687601f20000028090ee4a9683192d7d408605f0ce914d11e880000cc36d985623021dbf210c8,
0x1d2755a446a779e0899e88031d7a56c277a81a20000661777a95b361585c63f4159b0508086219,
0x615b7a8a2001a7551cf3094b21800721fe0618109c270016b720182014b309817999831dfe5a482,
0x76a11201715f54b28c7d0006e1c1062a400445022a8b5344a3001bf21c938c23d80d58129c8660d8,
0x9dd7a5a4271f400661807a95b361588ae348fd6166d1d9dc7d9e0a99e87d00082219da200006b47d,
0x20000288806b4955c9da5adc80607d2089e46998691ea8d15b560d81f4009de78224820007d31c9e,
0xd15b79da7211da99a3059c3f560123e24c0e886001212791a629866f5be64caf379a726d089d588,
0x69da06fe1021e30019e579c341ec00450e84e44229de53e034561e78c0842240066193799e542018,
0x1f400358e25258b615cc1ed9e70c7d32181202779e0829e88631ce45a55b5e98a659f52243f96a6d,
0x9dd9e70d5b5ea78a488e9e9697f9463917d92c2b784268c07d3ac3f96a6d019a084080001e579c34,
0x619a23105b000806605f619a01d1219ddda679c39e1677967a970380d0867b08e1d000330c727a03,
0x621cb7a818200003309e1d000479181eead535d07489016d3330949605486f5bf18874209214698a,
0x53d61358d94755260166150d3241d01265c5a486481722000062d91428860019e691c38d1583615b,
0x894f149388a46168e79919065c379476174c84399325400358d954972150d322400200db5622b,
0x640894213c0b074001611f9df1f80056d8872de97a81826c0048095605803211d1e56177c2c54895,
0xa6669b23903076001214698a1d1986199f6f9b4688de2009b36086561202559e6922f14c7e47580,
0x74e410a87e000894f14f77de13887b615cc291e6a381872d191d86d321934215b6217a1f5f869c84,
0x1b429032391d8003207e53cd65485434dad241d07694d57ca44668e1f80077de1595da6b4c2541aa,
0x1201f981224764f14f77de131ce21ed5b26d7a615cc291ea1f4e4a3818721a72117d76d197e044,
0x388ca69d484f152290d91528e4655f119dd5f47d64d0a40d5b5e99b7aa6a8fc082000031e0726c7d,
0x92c6c664556fc442100c8e47b0018b189bd388ca5213c290d9a3919119cb81d88218001d98b189bd,
0x19e70c80660c75e8864807e6041a721cb225884f14f77de17e0e21ec29615cc290e4a397d76d19,
0x48076218c81f9c11e42c3088e74c8a0b00064d81420895c93c0b0860015b26de97a8760601982076,
0x16c749de7820a7a1eccc36d985602c62c626f5be388ca5213c548a436454a38d34644870c800b000,
0xaa41571c4d975f7900200d2157ada05addd1d0004f0d94cc5713a2f67819331eaaa4561363c16c00,
0x6297d8687667a3f8bd9b0ec2a8b43e0f4fd1d8001d23f8bd9b0ec2a445008b4b20f8fd1d800065ea,
0xe93e1d80066d033f57d0ee1a0c8002704e7607656de97a818065cb8bc2f0a83296c2f000d842958,
0x7a5ea060197204a900251ed7d039039699b0223f128009ba156807b0022d9243e0f40c968328fd58,
0x223f0a8000bcd35244a3610a5618a5f5db8c83e0f4324123f6781905c747a8250f07b0bc0056d7a,
0x7a82a001934ba779e0825de7a0bd0856d7a26de97a818065c87e0351d82a8bc251ed7d039039699b,
0x679c35ea7820a7a0bc1a4793c4cc4e15e2f0a80072e076202f0005b479810a8cc31c7d679c356c18,
0x66cc40c80037cd34f02f0004e15e2f0b0001442c4891b62c626f8e232aad535d00a998330c727a77,
0x9762f8fc2d0959b96cc458d7d878320007f7717d3119b8fd58564f90d4000b02fab54b5407f8b17d,
0xfd843acc48fd9b0680061d896f5be71dcb60d1e0c91b291a7a3919118354f15277cdc3e49c15d58,
0x61f809c00069ea061cb625206058378c1a000324812206983721cb73188519f82dda71714299939,
0x9de782097a9e81a3a4c53998a5f49f76c276242e72d1e0609a7a91b17aad4901a00120488271045c,
0x60e782097a921e39e98131427699f8170cd6b666039db41c1a001bf1e1e713c27000cc6b19e70c9e,
0xa3832000cd999ad0b8000fc0a41a1a0f00e7a8270019556c1a6609b7a9e9061c872d89481224be77,
0x9c323342e17418051e57a9800f00941a1a860455f5864ed0920c350016b1c5da465aa73d4b460a4,
0xcd174410baa909dea8f80e76c0c03000061ea02c156fa19618097da3e61016760e10f8410023f,
0x7d9860d4005ac3276a238fe3e6b59e8880f035d87a816aa427000356780c5ac7988e2203c0b7a80c,
0x19b2a502400605f072339061e95d115d1508bf1280076e1a9843e0c63e4a80a104007a8b1065be,
0x1aa5f864300292a128005695d418410019e0d6a9055be619f661190598e19444112a3e0f81676035,
0x8657d039ea2a4414097c1a9d603000061ea2a44112a1a9840a0c52a128005f5025f005759d451dd8,
0x8fc270012f47d90038009de785de7a0324809ccd175ad76963462ad52dd2754358fd9b1282e02a1a,
0x300c0000e619bd6f9a64699f6d14b460a45428e464277a8b10651d8fd610ca413345309c000546f,
0x699862305d815f661027000c5031c170de9172926fd9e055be335a66188c176057d9840300009c82,
0x1019d41a190fc450265a509ba921433395637c32439ad7684a58c2e001c170c5ca49bf678156f90e,
0x19e055beaa58603a779e0825de7a1042e8f8167603e0343d865045c043651420b80066ca940072,
0xa3827001204898371dca7300c6059378c270b9e5174386fda77696e570dc464848c149460a4a380c,
0xb1be52dcf6188a7ddec698350002f1bd1909d4b73c880b8dc22a047b1a60c80053d498ac2e000a4,
0x40da6629f710c001bd1909c2cab54b6f9d2619f76b1a66fdec0dde69d18006df60fc001191909d38,
0x9067398c27585660282c52dbe7491d9dd869e0825ddf79e8a984dac4001f762aa0d4003159361dbd,
0x2097715a7a2a6184080a0264f58ddc6822288c681a9000fc000c88c6b4533ee2f0d4431bd500fd19,
0x8600a0264f58ddc6822288d7d385021a06a400430018a619916f5be385a60b0236d1d84ba7737278,
0x88a231a17d3844f002aa0280993d6388a2319c6a3744a001bd6f9a608db4761219de78209779e8a9,
0x96a4f58e2288d7d4086a180d113c007625d0b44a401d63017f4ec454183c13d639417d5f10213c00,
0x21067c1f761179de7820a7a2a5001284a001f7486770d278209777967a2a5801044f07e1302809,
0x7514713c004851f699bf601e67943812800370567856110d8713dac699bf1297747d80799e50e043,
0x408205f0601f24515c004004f841a67dc34795f6600510001f7625daa81e0263a0b6505f5025f005,
0x3017f4ec454183c16e1a9400a0c64f0fc005f57c4085b0004f86e130280996a4f0c65b940305f65d,
0xb0140006f542ad52dd27543f10eac0b1be7716312a779e0825de7a2a441145ac7dc347958015dd6,
0x46c27028000b02f0c91b52dd27542308c002707337ddcab02c0023f66c140d51b0b83f314d361dbe,
0x7980a0019b2a50010072676194180a02445969ba50cce51dd8aad6308dbe61cc58886fab119772ad,
0x8b0230011b09c16002779e0825de7a1040a8f8167600d0f83d864e15c104628726090d1153b60184,
0xad3b93520c350010d401152b43200073118cd439930b00008d383159361dbd4b9a609c005414b,
0x746205d841000320fd022507c49441746205d83f000a90fd06424ad20d350fc0022cac495161f03f,
0x43104452507c49441000dd30ca8114005b04110400344c02984300072104e030ca8104002507c,
0xfc000fc41128510d44632c350006e1c0c614400118353b8c62b046000a8298b3128002507c49446,
0x618e17ad21125a66fe71840376c5ec0d6799ea7b9f43f104324087c0740010c451f041000a91444a,
0x28004e0c564d876f52e698320002f3714bab5d27545678561475176016667de66d21b6f98407587,
0x582e09d9b0743252eadab1d27544e6f98647d80599e69c5843844945d6177de18ac309742007a1b,
0x139be7701f7616397547078b38ea3350d610b44d45e6b5dc698665002414000187a8146780a0b119,
0x96e5d0c01d0019f07e5d07a3a5842d45e775dc40864099417d4089d051ce050001584d8b818002ac,
0x60dcab04e6f9dc58c1d86d9f07e5d07a3a585179de785dc4f9e95a6750605014000248ba330c420,
0x1588a74e2e2382477229089d80342788a275dd9f45c220018769dbd09c0066c6f464160b94bab5d2,
0x754dcab04e6f9dc58c1d86d9f07e5d07a3a5851720900050140023e08e3546c165854f46473570dc,
0x76119974160b4325344e96d778b5630343e850e16817d7742c001500899b1bd190582e52ead061d2,
0x9e0825de7a1b99a0ed068661602d7d4249d1a5ce9695551d433d80a000df3142f549df61dbe1cc9c,
0x7a59e0b150088141bd190582e0614bab5d2754dc6944e6f9dc58c1d86d9f07dd89741e8e96145e77,
0x6fc38030000040200c046d9b9a3e9004e8aa2c210a865068c7361985600c625c772d834780a705c3,
0x9cfc335b70680056022050000614bab423749d566c6f349580b8dcab04e6f9867d83406df79d1a6,
0xab51846d3c548d91500c0018971dcb60d1e5400c46c16464735706f0501a7713c548dc1500c001af,
0x2358e43e76e6c03c098640f0008421dbf078004f1523645406800388ca4f181224140018b030e2,
0x146141a3594f6dddf784c85902974d936051d6a905799777696791c1e03d580213692e660c40f,
0x61a0547d7d4b211068005400f1958371dcaa49bf055be171867da961746453ccd69ddc59d639580f,
0x794959d8179a30065be56012618d29311f66c085de2c4d8289800800183221c7732926fc156f9a6,
0x9e80c0ea4ca556702e1f03c003e8f31c80c0000c4812203d1852ead73dd5229aa7681a388d932185,
0x994170f23e4483a2aa4c91d090b57d92c1a001936041e415e68c0196f9580498647df69de782085d,
0x59d754141f05675994172640b47e779e0825de7a8643c0263e069583cc0f001be7d98607c0005675,
0x79486f5e68c05f61812561a047e7776a78209679ea4c0303a03c003414903cc2321ad1745c721da,
0xa4208b65d05c170012264948238906fda04066118c2b9801a0018b6152203d4d7408e364c852581,
0x581a0011e4600f388ca535d064d81429e46291f5dd7d8681a189be0541972de60de11094248ba40,
0x7d75054f4995585840b8f91d0257786409000e20bd3c3641a481220501a000626f815121cb46418,
0x61416464093414f6dddf784c80a5d364d810a1e61b4778d50166c090013c549df364d36b45d1d5da,
0xa4de956c080246537c0b6242c71d1e60c08001204898371c64055bea598602c0005c1a62d204880f,
0x3258a8198731423059191cccd3b0ae024000040200c046d9b9a3e9004e8aa2c210295e2d1c170d98,
0x12d7d18e7a9ac3d42d7c181e065d9d3a817000c98198a03c00540238d91b05854464dc1d40b0015b,
0x77c0b3142f61dbe271d81225d4642d05a5b0614d139638b40703619851a07740f58969476779e082,
0x22897636120780053c6c8d41f001ad121be7718758ce66297d7da64940380c6118b824078004f152,
0x7dd6d58da9249d34ac8d5f4f78455807409000ec334ae07c00655694ad7a078ec09ddc58c1f37052,
0x8462e070170018971dcb60d1e025e905cdf540238b11b059a24641e3240f6298707dad14c8c770fb,
0x68017070c96211f9de782084b5ea7a9a83d42d7c181e065d9d3a80b0018a5f51f07000991dd0dd65,
0x165e87d43471d88034004f1523640b0bc1a1209c761e9464160614d139c872d7e8b56a6040703614,
0x5a80f055e8249215f5db92c2b7862e9282613466364d5525588c00900038034c9629847d40d0015b,
0x4e8aa2c210295e2d1c170c083059b62c09388ca189be0640b47918604915f80d730e40d18a7d459,
0x2480d001845a990731c892d830c4e79298119863790d58695801e3e02c000040200c046d9b9a3e90,
0x8c18559d5803de97980c0483a9300c000109303a018f33ea1a2059d9a0428314551cce03c006fe02,
0x4640d53ddf785a70a5d37682856635030003292703c00604917d5fd174344cd490354869c84389da,
0x9e0825f5db9e80b0318371dca7f692171813345d231f6064157a00b0000f6040c245fd460160d089,
0x7d9e80640c0000100803011b66e68fa4013a2a8b0840a578b4705c3020c166c09481223258a03a77,
0x655c772a926fd881700e5ea48030ec3718169c917696359d18971480d9d037c1b7554b030001748c,
0x6fd85050e246148034000040200c046d9b9a3e9004c210295e2d1c170c08025204880b56c5919583,
0x5e0e4071db92c1218e1a01e3e56010018fc9316701c00111c89283104800050e24614803c0073292,
0x526305600f682100e4063aa4c9684059c6387e246d14b03c007681259d369300603c0069dda03d85,
0x724b0ade10b42603c1438a6e462ad68133841490e6303a8061024c9696718e2401c0024c5536518,
0x674ea04000560060ea193e8400180092e110c4248b80f000c207c0d00181245f51740d01dbf0e0e4,
0x1ac140003a018fa18c479293b508522958f5bd18744a1018000444b6a1d80f50b5f0607801200197,
0x32185170937200d6b45d769f65d40f5f41004a3e56006968630504011e19508392d4ed018003e8ea,
0x6d9b9a3e9004e8aa2c210295e2d1c170c083059b025204880b56c597a40c03a779e0825ea7a01cca,
0x6d9b9a3e9004c21028b4020c1025204880b0198a621c76b40d605a76fc913903801c000040200c04,
0x56680b415001e25d0bc744160017963dce99d51054004fdd94b56f0480043ced2d40e0000100803,
0x709795f1cd0400004014038bb1acf523c120567618579885e25a069836685442d99c0e000b50598f,
0x10048142fcfa3a8aa2150b04000496437094a050005e57c63ce073528544120010f44d3221551,
0x44e403e3e605590340e9ea79040125e57c380ed5fd288355103800051ab3e8ea160854a17058012,
0x1dda9957a47562591e18b9611311a6a5cf74e122345a59d4f462701717523a4a38a759bd8524dbf,
0x40200c046d9b9a3e9004c210295e2d1c170c083059b025204880b56c597a40c0198a621c772c96,
0x2157f50d28344bb05676040006b8104c850545257e9a15cc98884100018f4a050545257e8bc04000,
0x4005050be715459108523cc0008005b0a05c005515d68848f014005e57c380107354551d5130e52,
0x589647862e5844c469a973dd38485a59d4f46270238e29d66f614936fc113900f0ce3e605590340e,
0x6e68fa40130840a578b4705c3020c166c094812202d5b165e9030066298871dcb2580776a655e91d,
0x403a3c130840902c0c0198801e655e80e00a799e96c6b8a0764010000100803011b6
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 781 86 0x6000000000001b40000000000177800000000016ff00000200000000000000000000000000040004000540004400004444040000510000040404440044440263050428b721f8000000000000000000000000000000000000000000000000808008000000000000000008000000008005184920d88f0fc0000000000000000000000000000000000004000000110011001101100000400000410000000011001004c000028138a20020000000000800800000820020804000044044004440044440460040004400400440044444440c6000211e0000000000318000000022022a80000000000002028e2c00000000001000143160000000020228a0000000000080002101004010006008c0128020925dd9cd8ddc0828a20a2d99995dddc0b049088258d998dddc02082000095155515544000444924104024b2c8208040a1dd999bb822222222492496492496592592596592592eeeeeeeeceee0000000000000000000000000000020400000000000010000000000000000000000800000000000000000000020c10010400c20c808a0c20c3080a800810c059c1800015d59591150041040000090800000014848000801111155501444cc4c44441110410411000001910d0000118800000108000015484004444c4447e2db3dcf5fc0fffff1f
      ((Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 132, 0) :: (Nat.shiftLeft 1 127, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x65e0a615945465d949aa17e3f05a010326b67616202aaab168abaaf54962332b20014c53d6833d68,
0x326b6761689dc1a0e0267ab3000071d2168580055d4e6d57e3f1186bdde781837e9fb720f070d59,
0x974f117ca26a9e28fe6a2980c9366b1599da0e1670627858003f118289aa779831b9af9745f8fe6a,
0xa38009c0788a4217d0bf864188400f01a76ad4001ee6ba0d9d705c989e151d038876b4001832cc6e,
0x8741b2f23f86416a38006559ba39c1725de78a27854a60e24dad4798a4217d0bf8641885c651f66c,
0x9ac211e629ad00078a15298389361415ab4000f86aa8e4245fad2019aa820e9c9779e2850a66764d,
0x6b5f685a8ead0f173cb7255e280a287219e68df247a6b05d9b1f617858006aab4724a180a4d679f2,
0x62208858003c53335533001cb7e5fc70d5965e0a615945454b5faa594a6085aa1a8aa485800acdb5,
0x700918cd1324eb30021752d83605fba38006158882217002163c105721e24ccb7460b37e98352d85,
0x61a4bad000a8aa4aaaacab5817e5cb3c1c8acde229ab30014bab54c53d60342ad0017ea95817ee4d,
0x3c1370c601721c01d227348005f9817e5cb730f041602721e2684a69098dad16965d9482ab500185,
0x1e8739eb7b2b285a8e461b5551ad7dab3a86b552d8561a0882a5165c2b7f15c565cb3499b675f2,
0x10a99a68c71043f4c2b3002aaab2ac001ab66a779dc006d5546b5ab7da16001e7349927aded738d2,
0x551af6c9de781f42843280417aceacab57e606b4acc006359091e4a84c136edb901e2f3ccc655a98,
0x6c9cc7160266a7e06e5f6323d93d946ee5796428acc00615868220a9442a7f06118dcc3fe0465a77,
0x9b2b600216acd143d2175454b6adf37d9837e83b788a2acc00a3ab35454b6adf17cd7e605f97edff,
0xa0eb90026a8fc42ae0006e60f0f210ad90136135122039b07409a2796dc0adc00630d59093509848,
0x406b80a82b905c596c6d09abaae64410810806bb0020f84c3c1226cae80003e6d0183e89d2b70443,
0xadc008220a0aabb002b73ccf763ebb6319490a4691026716ba042011080c01e5889c2a70683adc00,
0x6310d9765b63eb81b4260aa6cae613044089b6b70002b0b679af4000ec3c852bc00298a669a31eb7,
0x2cdfaaf800715c37feb9001183f1837e9aa2c06e289de78abbaf2bd905c553698ade996ee9a93cc7,
0x5e13845b9afc439d26b01833b02810a6490a1fc0d82a9e6c1000781ea31b000047d2b1febf00183,
0x71641af4390ea14b08006ee4f6310d63eb95365f96e981b4a678a992869a3c4f831dcf1c0567ca14,
0x726428098c6690d96d8f716410ae8d0a61105c117ca6d1bc3ea212b10ec3000b5298f8909aa6325b,
0x93d31b142a9ac43029391028b1f0748c6c2002829e47c1d0338c66b02ac50011b3cce3b1000284a2,
0x2599ac228040a1f0748c6c3002c278ac33c4f873c70af86f7ca02850170dac46e61363d0d631a1,
0x6863d91a4f4c594714958a2c3b16c6806820c6c30007c1d231b18000283f9d1441d934364e2412c5,
0x17045f29b46f0fa884ac43b1400298a1788a6000f13e1cf2dec41bdf2809b905d9a84d8f4358c,
0x942c783e131c017046c5038089dac2002039b07c0b43478a367259ab16c5001b9afc904911a1fec7,
0x605f97fd182a9c53e25c2998c90ac3002b76d5adb09fa60ec36a8a69098c4350196d8f7169c7fe41,
0xa3583289fa0b400a6299a68c7a6ec2b08008220a8f6bb7f0286325140661262c500151b0ac20028e,
0xb0ec561551addad7dac2535c5906466310d4058f66d50261959f42d269e23cdb984c177c86f3e1c9,
0x504d00014c53d6034160000e72294747ce6228004c14639ce7000f74ecd54ec00406612628d0017e,
0x1a8d66c1b33e46a001e99597f358001554142d38464d6314f931400671ac75dfe60941000d019062,
0x715ff2611314cc62f9e0840108067f9e80ca206a34152154d3599386cd9c7f9dd710550015831552,
0x8099a6826815698a669a31c6a10a0180c150c9e0a201003a131540044ce71da031046a0014d55950,
0x1134c4da3140080603054327801007e1303847122884d0f37243f89c729a27b6687a8e06a001bc,
0x460610a2ab6d4f8945546a8a618dad7da8d6324f9293b63d9b580553149854298a6442a68c71a82d,
0x11885e8e5454b5fab71a80029a5b5faadab08020e13154000b54bab58585e0882aacaeec57e9fc,
0xae64f53698632994369a63cc71a9b5155543e1ad1bdf205e136e6bf10e6b1854b5fac1604aa7e42d,
0x9ad9b9ce121e51e1c80b8c4d000185618639446a001f97f181aed4b61455001eb739be7aab30b5bb,
0x6c5164640054962330cc001fa9602a3e40005810780d60004280682a2c4d088167e9e00c6190d810,
0x46631aaaac1e4789ae813314c53c5c1890f94c676b15534000332aeabccc000e967d226e206771a8,
0x565944e0006ed8c8f6429164393994091c352a988a2993429a4dcc763e126e4d6806971040d01d46,
0x1d4646631aaaac1e0cca054c53c5c1890f94c676b15519c004e192341ea340007a0a97e5fc70ebb,
0x1912d400457286c8c6871e4640010f445d0a4a0c6b10f000360aa79464008f642938d6806971040d,
0x7406ca186c000060fa314b44519c000ce6c19d8dab0cc5314f189197f0a90a26543c5c9a2510183e,
0x46112b46643cab2c5fc1b0a9198005556634cad0010342cdc2b52f2ac007f2651710f3b4ab41d1c,
0xd86c000d610a01198004dd8f849b91920a9ac7919a4e35a01034078c4640018dab0cc5314f19e6d,
0x7f26c43ca90a23e921c30c60196c7b172749440819e111e029a04620026b900791ee0119e73089fa,
0x2741ee01a0a730c4367ea40088b10012d49c881b0006e51e63c669398dab0cc5314f1b03318919,
0x5314f57ccf18800a6299a68c7190628498f1b0b10fa4590e4e0844280682a2c160c40b8c26b1e462,
0x19000340627a0a97e5c394959636aaab16833062001926edea18aa15956165e40162a5536a3ab0cc,
0x1087b93a6b0cd197f02898c29a040b026311880080682a2c227e82b1013c514756a0e2422677c187,
0x669a31bdf28506246d054c5c87a1926e58c7aa128f64563d9409161a6228a64b11da9a1ca2031c64,
0x55c6463242298623e0552a864001e8ad5c8789332dc64000f13d1cf1c2be6d6162ddad789f6808f8,
0x7829972018168c2805e8941926e58ca6a0e84a10910c763c3b07442106284d8761f4409f064001b5,
0x7a19263242914a11b4f49f9817ec1b2c400191183f28e60dfa6a8d54cd35aecb365157586986bdde,
0x92cd000133450636d5572c4005454b5f8642c464001ea7b19233c00859ab7c5f37d9b20ede255dc8,
0x9a247928d3649b984a0e63d9d4dd5010872a2c0b02631388007a159a89c8702a189c7234c005f981,
0x3fcd5389546d5af779e04620472018641e884db9190006a8e285a0465a7738800461b529a026698d,
0x65024812638e5d10ac228066210891578b1000646161782abb7f1970a2632c4d053aad18c61732ac,
0x3890241abe38800619817e4aa4406394663650e2002adab0896410644186214aa1a5fc82a4e900b0,
0x161110007b1f51743c00720ec788b42dd3541c00224ed570d3675997ce856ad00001926e6123b400,
0x7a1926e4ed9018f445546d451780f46bd070006f7ca6b8382408a016a8f46d4b580a286810f57956,
0x6ac6f7ccb1001b22c5f42c4004290e2a8b07f11100102419888206373cb37e9fc652630a10043907,
0xe2ab6ac41d86446162c5e8721e22d1132bdfc730aa4406340251650b100192630ed225102c554,
0x89cf43f113605fb7fdab151835468f61aa771a3ea99106f069a926ba847b1ca734640065d9482907,
0x6058695e637023309240914690cc204427f25c319f51c001e857159721de7899d665f27cdc06bcb4,
0x585a8065a035c08accda62991d29a31e9b1069c4d930601c22218e785dc6913100164558cd33400,
0xae0289889e001b26adf14c4004c5817ed83429b2471f447000409063d18860dfb6bdde7823f7206b,
0x3c119649b9630ed63d1c545314290e3f1837e9fb6bdaa78181838186749e67856841509003b0aa3a,
0x418f460dfb6bde070c6b16a5a4cc00428fc60dfa7edaf7818170c16805065285a10a5a9602b47000,
0x15c7d0661d880ed63d58001ce7a1926f9ea5480033c9e4e1bb6324e4713154533605868f94100102,
0x1817e5fb7fe3e90ca960d860a10a546404c5ab7cdf655d9d06c560ec1d730a75427e442838a233,
0xa855f0010241abe55db56bcf456000505e8565cb7e5c3504006498c6ede75610241abe55db550541,
0xa9d8605ea68f81357d101a44f9aea402aa18c0729b420934a544e1b1d00b9eca5001c6a15001caa4,
0x544e2388007a15c565c8779e2675997c9f37022766d58605fb7fe3360c240950a859ab55151465e7,
0x7e5fb7fd8342a163895455dab7c5f37d9cc2a8a70519d0ede2441c815e20864c42fa96388004c49e,
0x9e506731fc1b8a5001b56bc4f3f1102b0a5001413c0a5648ed79d8f3890241abe55db52789e00181,
0x3c0b179d927a15c34dc8779e2675997c9f39a26d8542e0e214295546adaa4290e3f18864dad2de02,
0x6adf37d9c36746f0ed4a441cf2b08c1c08981212845a0198185021914ce2001e8565cb7e5c334c00,
0x88500001cf2308981100849a0198d6804415199f328e9819226e0ca001024188c46400619118fa16,
0x1e5003b58f642348e42280442105404d8761027c2940048daf779e07241680604109965027031078,
0x34d92631bb79e4e46586444e28fa16551c36c9f452a98a669a31cca440dd184aa301fc902292c024,
0x1d87d9f2731004210536388006e4ed3561063d3e120ca0020aaee477f028300002794b53aadab0a5,
0x298a16a9e2452bc7d82660dfa9b1ab2c06e9e42a328e2848d68040d01e3189c79706833280063cfb,
0x330795314f9ac5c1819d1590b862837062c2fa1e45c3b1e2119c05e178001d8be312762f8001b462,
0x945e6e4ed3560e8418f4f83b4da281010f1da7c178001798f051f43ee213105e0021220407ab231,
0x5fa4590a43605c352a98a669a31cca55db54c5143d1837e9aa6bde0060168040d10841960f90ae5a,
0x7a15c721de675f27cdab551516bd85828f41a5863fcd01a94e1780034d92631bb79e4e301855454b,
0x4ed8f84c17121f28a03bad88100056165f2328000a8f9ae08100107548cf2945e3c06479cd264a16,
0x5454a4c5183f28e60dfa6a9af78025204f73ccc68619966df39f839204006e4d583d350e881964ca,
0x6055741958781b5168c63f2411ac340ad519f5aa0c1f18619b388000b557539b55fa3d91985651c5,
0x544f9619817fdc595d9482869440de169e0485af40000419587805a1ae413e4004390a60dfa7ecb0,
0x6adf37d86f0ed10378ac73d21845aa05c538368855a980380aa6632a683d31c4347ce2001316c9f4,
0xd41990898001948220aa00289449844c7626a842600018d869465765100000f73cd8f3890055157,
0x7e98326000859ab7cdf61bc3b78910af9cf1c11483d817e5fb7fdc553500262570a25906c1d9fa33,
0x78181418f916951905aa0ac3483e7d0e8290c1f49e417af21363e1a880c60c000551572610e428b0,
0xc1316c9f4544f9619817fdc595d948220ab14690c5109fc5a7802007a3307800428fc60dfa7edaf,
0x8043092835a468f06c30000339f42a0c6010c24a0d691a143b1da6c22800228420c000389b9261b5,
0x86098a28768d1960c18830a7d9fc2e0c00022a599ac300ec36a4c300000a10e2f47c3d260007e823,
0x868c632d350c0003dcf363c7684e8a26036001862165184e11651b93dcf33799b485af779e0094c6,
0x13d1018cac73e417154da6299a68c70c1023d1882ce087e9af780230967f0ba7d65a340d9b984d8f,
0x81e08f42e9f588450364851f6a8e683c30002c62e8e71cd7b78def895b40d8004c5b27c5f405c13,
0x7d86f0ed1018cac73c709060271596641a0536988469905e9aa5a8831c0a10c0e80e3251e2867c25,
0x8c6c64d9391cd7b10d91218e8794f29d9252f41e0013544cd8228003de2230436002160c1546adf3,
0x18dcf90602715b513df27d14d966983f205a641b6bde0a6a6a31c366e48a1207e1da13a258f02440,
0x6a4f46948a1207e1da138c67b02430002a8aa41e52d4eab6ac0c10e42911184b064e0a7e98841994,
0x9aa6f25e417156e2cdfa08c1c7820f2f09b5c4cb000c26bde02f40021d5b2a8b07f098001025f203,
0x2f0e611e1363e1a881b232dab7cdf60eccb0013452486625b77bce6000c82154752613234e200188,
0x7e2a39c005f20180da932d8160dfb32c0026110439a79ec7644ce03895a56cb32b0637ea4108de0,
0x83c3b788e81207e1da139c8120d63090825066333a0008a2321ca7206835908e8002019ec2378072,
0xc5f27d03b9b0481fa138c0123e40071a043a15d6199695d949466e268769c4e8001ab15df17cdf6,
0x6adf37d99e1583b8eebb65257964283a00061a576520882abb9459826a3b3e6376c8697d09a00023,
0x324c82154784c431227c8c8724000073dbc56cf9001817e5fb7fdc5a96a339ec644ce8440aa2695d,
0x7bda83c80080e329c6c6694720ba7c10d4105e1363d39211301cd7b481ef6dd20001f4a59b250400,
0x1896ddef48000441003e55a811969b920400001207e1da138c67b9f18f1d0434e4844c0735ecf2,
0x82a29650137d2620482b84e4114dc54815f7bd56690f63c8005ed304a5806116b57c007be256c556,
0xac4790534714866e84a481f84fd8061d6b128003ca038cac61ca7c10d0021d5a56d862a8617e5fc,
0x128007c9f40edb204a938422f26cbc5c500000875695b2a8617e5fc82a29650137c9f40e4129aa13,
0x3c913b1a0180e7b1ca31129103e4e5810e23995a56c47658ac84e699bd8f6ae20400319c04348147,
0x9a26c068e80018f4e58e211305ec737bcfe78db476973734e6000b52aa2e394004414738ce2000e8,
0x80e32b187244e7c10d20388873955b605ff8b5c539a1314d743a15d6adad7d8300018695d943aac5,
0x38ce2000873955d56d74619817fdc595cea6567132c006adad7d84a001b90c17a32d0a69c4a6d5a9,
0x9a59595e590a09a001b56a6035f10a409a71297a8c9a50f4e284ccb14ccb0011a47c863980044121,
0x6503baf66c9042671642389207bd296117d5ac9a00191219fd38800605f97edff2a9c52695d6ac56,
0x5d8c93789a4409a002328c47e3a00084c17121f280e325f1a41cd0a69c9a5695b2a8617f20a8b839,
0x184b318dfa9a9949ae4106dc5964ea0017a3a1a56903d3f21305c4814df480db25f073389204fc52,
0x60dfaaed943e5880a82b5766b9045671659078009aa3f0e5f2054f9000c9321443c8005695b62208,
0x93dbb07a9fa62a0a669a31c303dcf363ce632c9a409063d17c80603694763a27b0fc0a69d0e3c8ea,
0x6117da7a9d3f8007bdf5698ea0016d5f5ee699a87dc9a0009860d817ec980010241926380300018c,
0x1a40056ead3a8007e5ff2a9c555e5c4c5b27d15d05d861a60a84e576e1959c0fe3a991139da1a400,
0x9b8fe0015455c6f484006e43d399000017a0fc0aaa124aa6ac3a9817e4692a91a55db96c9f484c17,
0x1c52169d204fc525c97668a043f95b2aa2e990a414800605d28b65c0826d069f66ad5d61a57654fe,
0x536a9715ffab1813a87100298a669a31e9b1a4e84021305c4814df27d2036c874399a41cce24adef,
0xa6452a68f331e9b6e46984ec680c177c9f411db24d121219ba69d2b9ed777e1ef7d5b111c00a7ea8,
0x1a40011c8726071a610aa6616a697a6a60331ec63cce632c47001104392c37852000872610a1c698,
0x7f2490ae4810a019a8157c839290007fe3e8b5860955d8c1ab7c42f9a471000e51295b5758161a3e,
0x5f203695a93f0cb000a4605f97edff8f983715860a10a575a76adf39a4566565932c005695b618aa,
0x7e63e2a98655d514c4fe0010a4454e605837ece20029f5ea99a68cb324c8111430fa7c69c7a42a31,
0xaa2a9388fe6054b53986184aaab5fc926ac0ae484980c9ad2113db27d126002019a8157c83949800,
0x69c44a66a29f29a648c95e0c7321eb739be93c1e0f9434b0004044793d26a7e98a64cba68c732c00,
0x64d2caa2163faa96054e2a9fc154b049a046fd307ac5e6492e7a1d34b000739be7a1300029fa62a0,
0x575c8789ab7cdf60ecec0015b2a8ec7e5fc59caf70d133c0b4789c83b000aa0feaa581ab0ea4d000,
0x404b036d2a29000605f97fe3e715860a15d6adf39a456656594e4007ad927a0ec605f98f9cb618f0,
0x631110015b568614460a614ec0012c4d29f69cec739524c1e893d8c4353956d5a290612aa0a7f185,
0x429185757e6d5ad90d575e9786a62d9b0940ba6d445eb649e872d05651995712c001ce549c57a25f,
0x6d560001eb33d927a2a24e6a838aa9156b22a95f0029fa8139000ec605f97edff8f8aa60d860a20a,
0x5e84432699a68c73208e8c47a9f1780f94323800694fc23a136e43d5088e002a838aa90b68e55d18,
0x956e5d2408c05b090917d1172fc5b0004611548118002912c57dce549307a24f6310d63d60a7e98,
0xa0949005b00042105461cc004145b70d6e72dfc2bd095198f1cced5085b001f97edff8fa2d2a428,
0x155182a9b555ce50029fa617a32699a68c7320468c5a53f1b56a6033957c1ce4e6305b605f98fa2d,
0x8e7a9307ac5b16c00395395e92c3b05ba885b001817e5fb8f9830a118901a92522d4b00038a8e,
0x60d0a4617e6a6458b494518007a2a2a90eca95817e5fb72d833c118721c0789a980e2a2d07444d2c,
0x8b5942525995c28210007accf4b192a69bb31d053c18c3b58f518ec320c9514842213221000605fb,
0x1582896498000e5a7d39a617aa645b211ce549307a9e821c986ecec42918605f97fd7e6a5c5b165c,
0x11c9856d5a1860a61447001817e5ff261c526000079014358f11c470017ead2c59715d651ab7ce57,
0x9382b98a6a10887001bb414f03b4128a57aaa0b1aa41200021049f404800739524c1ea7a0a421dbb,
0x6324e260a445c42136012c4001f4be2900080e32108411cc074d9896de12221f0260004159463263,
0x31c6f674396c887375712fcb14252e2bdcf2b0be1a62ea4c3b048006a6938103b65a209c07d2f800,
0x61828576406adf3158690015b568612aa0a7e5fc61a40614b004934a7e985e9a7a6629a68217c9f4,
0x7fc698f9bb414f0631073b65763dc08cc8745c919157e27a9f5e9a78a8e71d0120008f24e4521c00,
0x1cd094b8745e27b1cc006307293a7b5f0731cc003b6125083d21400215bb3b4f01a400049817e5fb,
0x9ae70484786c8fb868c423c007c9f4485b223c00a7e985e9a732699a68c7320468c5a52158f22523,
0x50d2d3a493000123f8dd605c352d4e578612a9fc900552c12a4b8af225bf2b0ed8119623c218a479,
0xaa402a9f27cc216ae3055051268000e43b7da936acaa001fc8a42a900217c8390edf6a4dab27800,
0x6812a19a4e920930f98b1fe8a488791ee033a4456f67b1f549209a8845dc2d89e2a49a5b660249fa,
0x3388c00298a669a31c8c230001568e615cc810c06349a00110225bf2b0ed8489a231889208c00204,
0xec1d730a79fa3381283669a06412a84491061e05341f8047b07c0052d4e61a3e70c9a2314d5794a,
0xecad174a7951b36d8fd6c1e0060148441f0008c605f97ee3e2a58361828546404c5ab7cdf655c1b,
0x9f03e19e1263c6c23000aa216aa45e4148f07eaaab0ea605f98f986544cc4c5ab7c5f37d94c53d57,
0x7e5fb8f9860a15a5764060c4a6adf37da6906c3b074279d6282310963cdb8454012027000421ee4e,
0x1b77c1ee3b89a0006619e4e19c004252a36c8f0006a615783febb9b9fc6959673232811a91a800,
0x9c001a88f2320180e7b6a4678498f1b03e5dc75938161349e4593f638886ddd819c0022c4c8989e,
0x6055b5698619e176217c80603442489ecac2cdfc358162a61263c6c425771d44d27a1a4584b22226,
0x12d5b5686361a6312c007edff39c670018170d5b568632cdfa6225a9a81c8659d26e0e12c0041427,
0x15ca40519d864710015b5686a6191098c63230005f20180e7b358165e0768491063d173ec4d19d81,
0xbe759fa33034198c21d050ed0bc003c0ed63c8c605ff8fa4319d865f8420355d441171c5ab7c5f3,
0x99d89611292c40035a01034078c407001f97edff8fa43618285695d900576adf17cdf69a59d06c1d,
0xea9308800674aa0edfa86693070aa00042034418c536638882c5a46dde13bd29601845ac41001f0,
0x96841806039ec166a476811173ed96136699bdab089e2881c8088002a9f2a443166640864227e83c,
0x4a9a31c2763107938c012c7101e1263c228fa430bd864415a5f81f0018170d5b5686a441cf2b063,
0xad028332405314f244ad17665951b6454f528dde6c0270017a695a98c8220001fa7e985e9a71ce99,
0x7c006d422aa15715554aa5cc2985e809052a427634c0909855f94b09c00aaaac3a9815f9fb8fa5b,
0x5f27b09c0007c5b3e10e09d18a3a9fa617a695785f2998c67ba684502cc73b612488079398c1fd2d,
0x2f1130bc005e27b9f17c43c8c6057e8b6b4914247c95d075f66ac1d000843e10e694225e2314600b,
0x8c605fb7fce77182f5758695dc08aa331d08744c2f001316ac577c5f3051e0676192e941a54c4,
0x7dbb414f0631073b58f04aa8aa45e04800a7d7a09c6969c12075100bd7c19d8156d5a18d8698c12,
0x3c1c0721e289cb41c9139ec7407c00aa2a9179052a5f97f055604af3894e23cb32c11007400649e7,
0xa7d39a8827414f041c1f7215969dc0210f889da50740034ca97e58170d5a56d6733827001074e159,
0x85627694729d2689b42e07d86616a798ea60a55b9f5880adfc428a707c00575696ace43e01f0001d,
0x1c13920270029f4e6a2a901f414d372df9605c35695b59cce07c0041d5c564d36659d7ccf0721c0,
0x33aac4b95e6fcb34292a2b2162245f856047219365a7d0b94105e13844653ec271e4789c01f00229,
0x34148d80d001062cd4e55d587805109c0007ea8aa45e414d372df97f1978298170d4b53aad61985,
0xa400034d24282703400859143d0276154b545835f9ab4c5aa7c65d9495717c80636be1ba3f8366a,
0x9326b6742f439316c96a9fcd10ba219f59503000328597d16a050df84d0901d951e2700bc00544cc,
0x7e5fc65e0a70c0daaaac5a0eaa96a4a84296150241958779e060d882cdc80623f55c168045a1ac0c,
0x675c089da51c8f49d1a980c7b5f0c54080c000d372df970ea55695b59cce03400aa2a91790534dcb,
0x16a7f931b20510e84c597c807674790bc1f001e7649e807c0ca7d39a8aa4035053c1077215c56599,
0x1e834c0d2a5f97f19782aa470cafa8568424296558540906561e060d88af8189567d55c160b834,
0x9691c0ae3f0f00065e40328597c9f45759d0518884e3f01c2f58d533443c000661e509654789c02f,
0x2884100106561e02cc1855db53085a8043c4c5b25767f4cd880ba3f9f595424af1094d0f0004383c,
0x30c590001610a01154001b86dae27e1810342e5e6b290741d44bc4b002164c5ab7cdf63d1570ede2,
0x870fb6b0c47d1556cc590018f0506c7d03e62e7c10059362213ecc4050004f9453118a3522478cf6,
0x12c003ec596766b1ec7d80c5900218164590018f2acdc3b6114bebc7d9d02e1ac66e948743a16c00,
0x8d47d164005314f1704b55db53d1aa6bde0060558fe440a86040d0b9785b164d83b53e0507b1f603,
0x3b459188a1299e26a8d8af0264fa6c840481640055db53d1aa6bcd87820e4f818156109103b63414,
0x164fb16d576d4f46bde015644202120507b1f603050001886e2846d6aa1f9f8388521d6745b001b9,
0x52d5160d7e7e9fbaec4170e5d2bd4d96e98a669a31c4b0a6ac0518f84866910803d0626d55705000,
0x3a9837e9fbaec3c70c3c0002724dfa1fd834894e3a54210554145af7804b000701bdaa8504100217,
0xf000a6299a68c712c4b001ab659f39e01b154004392863ced8484b12c006d451780f46bc51002ac,
0x144183c09d196fdfa7f24e60dcb52d889202890051552026805543928485f27cd9b12d4d54c58,
0x5152d7e189aa29a4220c808405100185828c0184833e0806aa101440070df97ee3e244289004b,
0x3d5b028dde17c0012c5596c5b0020aaedfc0a1cb8fa5b70c59000f81886182985160002a4af7f055,
0x87a1d0e05f2a4b478a117245354c488ba6c1e478a31217ca6b0cc140025b995c37e63e176546d915,
0xaa2a917905051bb451b585957551ad7d851aaaac3a97e161aa29859614cc5314f2b45b4258f66ced,
0x8c8791450916d7e56985828330b2768a020160003c4f82dc6f7ca280903390058000791e27c14400,
0x9385f0b8269da2809033900240020aaee687f0280cc2c78835946760d1e00440f8405f00058299a5,
0x8c9a53c4f8194330b1f28a056256500900082a40250567ca288b42670c2196e292a4650005b1087b,
0x8c00474fb280d438575194003c4f8718956609981e289b0317c83b160006b66c1615b5f82442451,
0x270d95c06500198266379b0230c5e07c83b78a7603e121b040124652f1745c8e12813c3d89f36570,
0xd4350026c17c5f0003b0b26c19c0078a280d4257800f84a101b04062c49195163e97b281df0d400,
0x7f4055ec230012d49dbd69a66824921a4001b04062c65458fa5eca079065000d91953a30c6500011,
0xaf0190640056d7e16660161a58c8791467c4242317c37788359d8653b6121a58b1fd1d489a61ddbd,
0x61608828c0aee687e9fc72c288f9c308c613e0a6694599947b0666c0cc2c9da280801a0001a8a22c,
0x841744f8530d4001e47d8c4fb02ced0b00083a6b6e47d3ec24000390ea1408c00451b56a6030915d,
0x6f49d6996f82e0961cae7b8350018b1fc49475227949d6116f0d4006e435841af78018060006e4d8,
0x3123c0dd8b1fd1d489a66f450771722c8180012d49dbd141a65ca092c83700218310689d8354b527,
0x1011d280d488d3a4f58427d6f1a2185c8c32e6760d4007d8183ee1d1205784066938356bc0f9d821,
0x1582c062bc788353b4d81b0405158a6ddf06f40562e4e0584d781746bc18000fb8721d120388446c,
0x3d2bb70da56aa5d9805516c23ae2730a99a1b6400618f144ed84a31198459392d4887f060000919d,
0x5f0794504a6a55d8c985829a5aee6e7f0283c497944180001a85d7c806035755a9eda95f9837e9fb,
0x8c61265c2f2024e060001087b93a7c69d45100ed8491e200240018f146316948506800061a79ee7c,
0x2e57209000320c95141a001056ec18a8cc8324460690912ea5092039eda969d183d14585da51016c,
0x5f9837e9fb6aa42914238420eae273af1e26742b66a1d968578f0219d824431082ecae5c824000a0,
0x6f48b908af059e0825ee6bceb5d024000f03edbb0b055120a49384b05866782126bc404741a5695d,
0x1000b515368c5896dc097c24e22c2c000243b4d81000b4f94506a31291896dd5a025f05f9837ea4e,
0x6bc4002c1a4d91d8c55a5748b1309e35d7e60dfa6a97990823841049cebc788a01b573068003b4d5,
0x1ee4e9f1bb024f03b41a001174dcda09000462175f20180e7b09117120a40b0f06ee4e058d678212,
0x6a6030b00005178068f46a6035f0241087b93a7c6ecf03b47402632068006941a6a6038c97c09042,
0x93974466be1055a5c4616766b0e0003b440515890d49a5d037001c82d1e20d400aa2a92942f0017c,
0x6a2670e55a575837e9aa0ac239a83a0018818d5b60dfb961c30e40037d3e1d87d2927b0dcf06ec55,
0x99c395695d60dfa6a82b08e6a02c003c1bb938c04641635a121000b475368c48b278d75e5254f584,
0xb20180cf42f5a50e1171d8a49ec3a3b4371000b325368c409938c00588b279895e5254f532611a8,
0x6e4ed228896ec5512e4e0584d5d2be2cdfa5698818e6a9681c8659d26e0e06800069024190e0bd7c,
0x5e1a79f27b5f10f1ed1445cc5369bb1e4989380b001024182f5f02c69e0180cf49ecbd1d9173ecd8,
0x639f0899e16b8160010e4a0df0680041d8c06a9fa629902e9a02c00aa014aa4a506800a600b06814,
0x7f26a920289026b06c1c001fa8fd880a95d9adaa6ad9d8701c00016134d6782121b0755dc9e45888,
0x6816aa2a90f0160017c0b1a7806033d27b05a4e0f86c3b4fb1f41c3249305800071835695b620b3
]

private def ch_1_1 : List Nat := [
0xaa2a90bc64068004150915416001920480b415096ec5512d4da6299a6816051784e41802c0040906,
0x6ec0b00298a64c7a681a001e8059074e159570f0701990d5c845e272bdfa1501aa7c721d27305800,
0x1857e56c2f0027b9f2c60281c002a8206a905800548cf030166481202c1aa7ea8aa414179024143c,
0xe0006a603b18090283f84cf205c2f9d82e0dc003e13b0d4005695d5f9ad8f66c0b82e0018582ac5,
0x46024024005f02c80e7b3d0481f9a584e31024090001c69c3521037460f45f2036948a3a04802613,
0xa641aa683845c0969e7b9f17c028433a1206942411d473fce3685d58100900114314240003521009,
0x55e07d03602c000040200c04759d9ac2b102deb434f7739307a9e87b58c6e41e93dbb05a9fa6178,
0x41a711e7c3fc433792051c24000843e010002175f20180c4884db9400e85e83f3c95a60d7e91010,
0x17a0d410694e88c4f31e81c0e00069c479ee7c1f0438c52051da5378ff0d40044c0b0917a3a1a5,
0x625b7480d47b9914100573439001b935613511896dd207b88d6460076dcd0e4000b00b3f0f32280b,
0x69e7b0717c3cd14369a90e51b0580002d146a4393e0f1b11b9070370e800696320fc393cce636944,
0x1866b9641b09000625b77b805761cd0140040430070006301e93dbb05a9fa6178a641aa68240e03a,
0xb024f9ec3e4ac436440550ce0324245695d60dfa3e42a9ae701599596424001889aa6f6565860d5b,
0x69422b01189ed7c0880069cdb9f043481470c000148242104709000409065f02c804f46941c6eeb9,
0x6c4c177de67342f0002f5695d5f85644650088005e82240435041a58c47a1f27b040006ec8e0c010,
0x5f07c10d188c5204ac0a93d8b08a136e6bf0c00005c83209f27d0224e82f5e57b44822001ef76d56,
0xe0000e1b81fdda491790e00046979769df785cd0e00005c119d8110012bafd8b84c220d4009ee7c,
0x12035001a980c356e613044434812b0898b088000e1200d435000436441184c38139f49d80f78036,
0x9a0330666c064007ca760b98582ac519c208a020000224617c80c353cc38122bf84c39001b922a13,
0x6d5a90801704e136e4f3398d4510e3065855695d0b97e6b66d90a469b19a09a3c8a0250280082ac5,
0xa26102c00028f43e0f16a603b11b91d2c60c02293c3702800694301ea310e64f02c3f02918490f2,
0x791c704c005e57b4480b00101029a79ee7c5f043451201280b6155d3244451c0a0020aaee6e7f195,
0x6963202de376de471c130011fafe1305c8220df25758582abb9b9fc19de20a25125cf16963202ddb,
0x6400789e471c19001a712a7c10d2b62c136e61305c8220df25758582abb9b9fc19de20a25125cf1,
0x6160a19c618a15b2517e97c0b0015d568565fa5f0800078ddb0bd3a064b519c3b8295b9b17e09a5b,
0x8220aaedfc185988dc280c6519d8327800f03c0005c1120df27d0434812b62c820640b8c9a53e020,
0x14006d42c6a60304c0b84db9afc436467c016c06943d3e1423240f574207c9ad9ac339b00500185,
0x845d8a40b0027b9cc7a1e19a8e00a0029fa629906a9a091780400a6eeb993c05450f45f1a59eec0,
0x51c82628d478c0a002bf84c177d03603c00b00781d2386359aab27e0a59b5314f86060170c17d103,
0x118580fc85d837e9fb6bde05465daecca6a823ae02b906491680a1f00b9f0434ad8b03db936213,
0x7c02e7004c29ab08084c17021f48b0361d00b0014c53c601710b40c9604c0085d85450d061810,
0x96e5f97698a64caae29a0a82b02a419243e0945a4ac43a0dc102e030221320006ab2c00a67004c06,
0xae41925c54465b32890a0d6d998ae2a10869a7004c29ab18d744808e935ae826028006eeb993d4d,
0x6e43522a2809aba04c0003cf30e0c68e2186699b9f80f0012b490432180a02800534cd02c00ae02a,
0xa6806406b80ae417142516a5b04cf331a228619b7dabc8a07e02a4410815804060000a03c3e02800,
0x4c1ea7a1ed63c16016a8aa42d55d4e6d57e041514c518580fc60dfa7edaf6a9e0aec2302e98a641a,
0x1074e1506498f0498c6ec1484a4e5e00714407001053c1075718f3b40b0019d66df30280073952,
0x2aaab01f04c0064812050100029f4e6985e299034120680f03c007a2a2a900d0340064a9a0600f,
0x1c0faa2a9041e8074d3154a97e597829c36155152d7e94a5d60d146d5ad55c626a81320c8084006,
0x6ed020f007001e8074a97f102418272cc13538070000100803011d6766b0ac409019eb33c0c0280b,
0x15c070015a56d882cdfa7f26a920289026b06c1300093324100012d4887f03c00aa2a91780764812,
0x4182c5f2013d0d66964e6300f11631144791e03e0401360dfa7ee3f70d880a82b576706a9958765a,
0x28000040200c04759d9ac2b1024065480a02ccf03007a7d39a62990369a6498f049bb3b41a84902,
0x30000294eab441ab15413df46bde00d80b00183af9587e9e055cbd16a019042b0d23f9f44265658,
0x2db984c0e0440b0003e4ac43031b53d00a02d4eab5b973eac84d93022050200055d21afa6b52c61,
0x14aa8aa6b96ed4da612693e990690241a9a0200baf80a55cf46d4050014eab5cfab193809b53d205,
0x4c1ea7a1ed63c1e14805070cb004000040200c04759d9ac2b10240601deb739307a9e87b58f07805,
0x100803011d6766b0ac409018077adce
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 591 68 0x600000000000bf4000000000017f8000000000035b0000000000000000000000000000000004440c000cc0004400000444040000000000040000800c44444263052420f721f8000000008000000000000200000000000011011000100011510000000000011111000004000000014505184820988f0fc0000000000000000000000000000000100001100000100000000100000010000000010001000010000004c000228138a20020820000000800000000000000000000044040000400044040400000000400400400000400040c6000201e000000000131800000002a02288000000000000002ce0c0000000001000014706008208004404d2000000000088800a30902400004600c40840020823dbdad9dcc000000000b7753115540820800029a99989ddc00002000095153755544400000b281249008218a08228e191bbbbb822222223014597492492c925125804964d3ff9fffdbffee000000000000000000000000000002a0000008000000000000020000000000000000000000000208000200200820000000028820820860a2aaa08e0880a2cad00908ccf597f3d1f140410400480908102000118480408001545555514888888cccc11100120130a0200b32a22009180000011280000d54c4440d54c4447e7fb3fcf5dc5ffdff1f
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 132, 0) :: (Nat.shiftLeft 1 127, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xb1de8d29d6982b52d8b85474a002635d5e92d98eb184111317d28007626075a2350577790acb1b49,
0xce73bd274a86e2397660b02c58ac28796c290a632da1f8b18f6466c730dbd28004b141862207928b,
0xb01e50a1dd90ac266a1f8b1a0d2d3b86621a2eb50906a965561434c0005e19e56d2c003e4fa73b36,
0xd4400715c222970931e1d40006458e29f4f0034dc1c2a0aefed38000e43aa36953134d001d6976c5,
0xd42ac23f520034ed3e5e985fe3ec2295a2b715fba55c2d408a21cfd7be4c531bf76b52000cc3464a,
0x7a1e95f1351126e0585191f51680ea18b0ad4a1fa0282ca42a0c6619584102a2b7ed8ea55fe3ec60,
0xea3de47c2b5310c4463dfe3ed28931cd7813c531c034de00026e9c41024e8b4e1e8d4c008628b,
0x514449bb2914431958417ed8ea55fe3ef50780000404dc593506e587eb55000d1d45357a4d6a2b54,
0x1364705a6e10d6a63d0d785087fa4bd400087cb0a02820aa5e9862bd51a03a8f778247d568b7a1e9,
0x5f0939c444d5400d40449b81691c4da2de87a74f7f966435e14224bd40005997029d66001457a28b,
0x680eac2b50d568b1361991e80a08169b82a97b16030440181b962b37e8955f32a251e0001e87a538,
0x255e00015b7a28bd4a6e10c44d43500001604247d480063dfe4a15f85e419ca08d4000d49e04b751,
0x76e23669f87805ed2cb995a58680217e8d1d46a94b61fa03508628b7a17c1126eca4160c40aacb08,
0xca4160c4229804102b080858e26ab27f92860176821cf8eb500021bd315298dff796bfb12c7b16d3,
0xd400017b4b2e656a19a03448baa750b18229bb2f25c1491f080aa610a0d4c0e0a83e952e4001126e,
0xc286223eadad6a824dd689f0383f551058e601283ed0d5d9c5530d32e400ca72a25f550000a022b3,
0xa09e90a17cd54b6d42e8817560021f2a242a01567fdf82c17c2e535d52826802a9846a3a8f791c28,
0xa2ebfb12c77a1db7bd9a2e756d2da0d5d524b7512e400758d4977570013b4257775b4c9766087242,
0x9326b18d60009ba71148936830f21b56000449b8161474ed3800d2cda681e0001e04b141861e4,
0x8ca82ca82a256e9ace05d640033b5192b2b09a218cb09aa2419c83b9588f853100867625416acb59,
0x37b56000523ef169d8ea8cb2bd6c000e4c5a1b5a0034e515557bf5610c0c5ec41d6359680523ee76,
0x515e1420449c64bc3c92d2400d584410d7b29c4157f584213c530b3d6da033b5192b2b3423270272,
0xa99ab0a82780b9002674b5ff797495debfb12c7b19db2859aa2df87a1e9d3dfe783594e35ad5966,
0xcd2234b14163618790b375622a2ed3968a4d28007819ad24007534a2e5d897a6075b4987cacb05de,
0x66b4b2e4003e736647392af3b63cb6d58007625e981d650a1f2b27cb05de0aac2d24f93eb36ce73b,
0x9b82214656965fb2205071356000b9d2a794fa3387e1c75a5d9814e5c6c08b1e477428b4ec2d59a0,
0x1c9e4b0ad3d5a8b8621958356001e87a669d5b5910e6e08a56964881419dd580063d7b49b5900044,
0x1126ed54160c6590280804ab2d580090a638b35c000a0862c94b21bd6c009e53e51a3387e1c53971,
0xd3c42d6c0065197d59db9de7a0a87298428b58754ef5ba2de8d71ff795e9b25565f21bd4577b3a2c,
0x29176d7800d6f5da2f529b84410d8fd74007a0a86397c10444c5f5d001912ad8f1126ec5f52a2de8,
0x86ca0b4f5d001e8d3de910a4298f17c621c25ed3515e4d7c0087e42796d386d2c8628b7a0a8638a7,
0x3eb5d9e53e87e1c741915c447792b3b4f5b2ac8f63c449bb5391c16d580073b5dd7b5fa2e184b160,
0xaced386d2c8608fa2f177a042d3f5b001cec5f5ba2de810b4fd6c008612c5821b282d3d6c00d58f9,
0xc073488e60994b7c04007270174f01001e82a168639e429ed386ca45db5d0019111f5b50971741e4,
0x4c55b2c0e135a8ad7c00d768b8612c86ed37918c78c3f27f1757d8b8743eacc944e15a8260690404,
0x5514410892c5c480035b1230173b17d7de82a041638480028b8612c86ed3794a097d8b0f6b374094,
0x2494cd7c009bb0708a5606f5b00142538d436a61c04003e4fa74a6e9c4482b3526468b2ade829f4f,
0x27d5f001e8d74a84a168792d386d2c5d8a41021ad7d7b7451596b5f0009724750ad358c61826011a,
0x6748822e569628dc20227e8c520645928975a32703e07c5b000dc26c575f00056136475c00057d70,
0x28b861704b13186cb038480b2e8ac6427d8000d7e8b8612c86e2bb4de457d286303f27d8b5c26f,
0x45a6f9a056d81e851555792d3d8762d6275384f420256aa709074b90000a022b2d88000482196761,
0x985513510b4c756001ec93a51878b9d58486519777a7776f0187cac3725e9867c35072b0b5bd7dff,
0x9bc563f2a4d59094d4543d24e4c75f97dd676260d5800370d49875f0027c150f493b4a9d65f824dc,
0x5d98629040456b4551442495400360d8d94749cec5f64001de76e77d8c00751d8b1b60001ff3ea42,
0x6398046954002d386f50d597e55279909567b75e4a176618a41011aad1808252800364d74f94a327,
0x4a000a2e8c05c1891ea483d54001e82a1282b279909567fd7e5f0449c60955041c5f29739280017d,
0x7fcfa99d9475a607635600188d5994751d8d825e2aa4eb1f49d58003e5d273b4fc5c42d580087d28,
0x9b81608851a9356000f974191acc47d2800d594253b5d93b01d299712048000aa29ad3d7400d8f56,
0x9b816146a40564ed79d697660b03560a2c2d580065e69653561cac2d7800557598267110f5900044,
0x65d941c9db9eb59001d4b12bfb1ddb66b4b683575492dd4759002795194253a33871e9b4f4ad6444,
0x8ce4212000623653e74ad3e637a74a003597b64298e1cd7994751d6b1765001db776c9d780093b59,
0x98f560013a535e4b51287b4a698f4a001884ed094a00087a524e94d81618791547a12812356d29ff,
0xf934acc96da0002b5795412f12a71242b4d9c002a58f989501127182366001e81097e108007b4a6,
0x190729eb294bfda6624f150851da91b69000bf1b13cda4003e5ce6404529718635d010b67a3218,
0xda8007bdf1bce07c1b1c7eb6b003694955848d08a313c50017128579c5d12dea3bc9bf838bfa976a,
0x680fb3964cc29e1db27158c9312579db800348cca276d002468f64c8ba4c001e17453cdb0004c36a,
0x97660996c4afe2576d9aa0a807e36bda5fe4976a8628cdb956d44586836a001faa1459ad42591f6d,
0x563700028c05f6b55b6db38499c44311174dbc00128495e44900351162cec980b03671dac00751d6,
0x9ead60ae61dc1907ac4529766dbece860cc9155813617133268f4130c66eaf9d1d98004976f86123,
0x87242d99d475b6a97665b12bf525345f9db7be1866a82a0369a31f87f925dbb6a00197651db77677,
0x48d08a327b12a04ad36f0036ea321848d58db800124589c5a011351b12ce7519476e77b282bdb800,
0x7e351b11d4651db9de7ab2b053002b97a61daece8a2451126e07c51aa29723e050a2f9dc0004c15c,
0x5fb710024298e1cdc800da95298d75dc36e6418d297710036e1021a2976fdb8008628c05c58675a0,
0xb3750026c730d8dd000492325b5eb114ad9ca3fc49d19c407dcc00b521bd593bdc9ffda3717a1e9,
0x1ca7add8004eca0a301105ca395b73640452b71260d9201c57a5f74d72289764a7583b6530976e7a,
0x92e3a83b74000ad2896dde80060d2f33779000d38a9cfa964096a11de0009529784b7700357651db,
0xaf37b000a0a301105ca3dce59ddf769b25f731d688665ad42591f7a60d92dd0db12a715b5d178e4c,
0xdee8c8618b27d634f14036f5c975d688e699a9c92dcdb0026c730db36c0028f7a60d924bc4a9c490,
0xc4b17af18b86205a32b4034db0009fa30a3de80d60ebc242bc0025d985d6651db77677b302bdec00,
0xdee2c97da0751d69944e15256966c0897777759a17af681e1236d2449d6d36c0036dcc34f785b43f,
0x5f1211446640db0013b11b1825ab3dd28c04417c4b75002180f58bdd00075b3b99625af000dd774,
0x72771001d011b758668c04417c4b4a0034a8bf71791e55264298f727a23336cf9739d0dd4a0a3011,
0x916699aa0e89666724b7648009b25f73221de6a8dd400dc65f731d69762adc400d73579766a88a25,
0xc1c1514656a5c39dd4008668c044172bb7a9671260d92ddc45036717445792e3fa9490dc775d5e28,
0x7463f648008609f62f79000112bb7ac49834bf7903671242b8de0009766175994776cc0aecb1126e,
0xdeb129c80d9c5d1d28006303f78f4a64b758b26c731a015259ddf79a30112bb7ade31260f7103671,
0x53a33871edb51e4535495ae2f7a1923e63249f755b62c0fde3680543ee3dd2a8c8609f570db00011,
0x44775000fb3ba4cdc400791926480098d6b5ac00795ed5b992002428c25f75a269956b000db9e542,
0xd993a759d497618b136dd4556de00057535861e9a3017126599c76cdc72611409ad0915d0904ce48,
0x92a872076e0021c49679dd778dab66682524e9d69946991e1883e8ca9017494007a1e95fb7c0036a,
0xdb8003e5fe4953e54975db95d8628c05c5868230c980903671ad09149400dba18a3058675a022ce1,
0x9c5d05e52f5432615dd13ba478fe4ca920e8be668b9ccdb9d6651dd1d5dbb58ad00260996252ddc0,
0x2b76674368d9d3aa32182b400dab66535d4b12bf76defa0a80da7660015d4d618a3017d9cad12659,
0x12618a3125001eddf190da0a54e8498628c36c0036d6b7fded64ad486f7c495907ac452958d87279,
0xc5cdb494a62aa67637602965f3725eb3b51332455e81f12aa80fa8c7a0a45f4db0019010b682953a,
0x634a510366da28c12c4a5e84b002180f92c4c2b327768001e82917dd98006427c2961c63525001ce,
0xa3218136474b130a8cf6da8002b97a9d44ada0008c25f7622697ac1b0c2b36c0074a6e9c4db494a6,
0x651d6981d8da80012f6ad8d94d81d8980aa75990634a512c00495ed298aa5098d2976636e6f15368,
0xdd5904955dda8a5861d273a71c5c4910a8c108002998d56531296182bb66a337500190494a5d8d8d,
0x1c3f73b77652757626075a678c0db9adcc2a4d34f36a002182815d4940005c11c484b002d486c4b,
0x4c4ae32a5ba31f98637962d6d130877098b000a039e87c58c3dd4006416e117634968c05ca312e59,
0x5658b00194669d87525e982c17582b99ec336cdc894609bdcc1534b1a44e95a5991ef63237784b75,
0x5cae12e594c446037779d4dbc065f761d6981cc0036362dd2119cec5c4b25a8c860a0dd2b374094,
0x15259de28c8604d91ea33b778000ae12e7503778000a6dd194775deb2f75001d875a60dd000de68c,
0x4279192535498bde8da8aa62d8c0fdccde1d211b1712c96a303eacdd0251650f800dd66736e6f,
0x94aa4824f79d5cc000ae12a7562c005453042d0b001e4535497a378a30ae01e75118008604da8c42,
0x27e6d4be081180010846b521b42d8ba31e8141494d1097311c9d493c9c415f5817aca58226d10800,
0x59d6459c005b55c27d81001eb117120fc055a967aedcf9304c846480122edba23889c059c00591e3,
0x86de844ad4a31e403e18605eb117120fd6a59f63651d897a6036223715c0131618526d9122210800,
0x7a1124f53588ca0bd68c81c58caa7503567000aa15259dd667109312b8f791ea48bd194729754555,
0xd8d94763747526099d67b536086c529b84410d3d54574438a54c675d98a112a8c0f8007914d52519,
0x3636519a763747536097a67b20dc181a0a1c521a64730cc539716108000f9ff8ccfa9bcfc10a7c,
0x5294e36e3097da0898529bac3110435457429766a30171604a15e56966ba3b82da93098bc3ba5cfa,
0xdc23200271ad0448153d951efc12e90aa320027c5294e8c232680fbdc4ee91de239e7659c0010a7c,
0xdbe329498861a05462b3ad272270fa0022f896328c80012671110435d25f000a51036f8c84a5457a,
0x24dcc9d51c3f000da18b42d67000fa7ff7c7fa8c05e5959f63651d8dd1d4d825eb22bf97ca51021a,
0x9bcfb1525959e8c7a012143665257d105e7c9cfc62cf79d58224c4200247930e778abe62c0042cfc,
0x8c15d4c5a08605814a6ea304410de84997b3e80010a1848d5c560a5108003e9ed2a927d744299cdb,
0x7353c3f0004d53b3ea6f9f36365374d813114a6e160ea1131b4f5511410ea315d860fa00233870db,
0x3e8aa49f5d4c52d2b8db9bcfb150f7964fca32184b1594c11c36c007a050d997d105e7d9327931e2,
0x4c4a336c00b521b108db7fdeddf13b57618a30fa65da0dd0584c442000dc8c25e9f1d8d8d943e800,
0x2827c280007b4aa49f785b43f36c0036caa49f754c4aea3218604ae001354ecfa449975b925dd28c,
0x109e4535497a0ae36ca0a3017044fc794a33ec3e0027c5ba333f000493735b67511407c48fb00219,
0x110484f43f88f18bd6072b40053a7c5ba3828c002a4445a848000f239e47108002e448944ad0f8f9,
0xa5cae00218605eb114adb042b0aac39506991e0703f18c6c3f0177714e4c7456a4f09873eb32b400,
0x340b9c4480016d114489c44b01c48001e37850892cb9002e2bc42b86ec14f4449bb070545195839,
0x8ff4a3f00063590294fb001305e491102b33e4008c197b9a260aec339c009dedf76cdb000480fc4b,
0x9b81514410a8d240021b2955858c9f27c0005f7a122f086cfc58d792e51c3ed23000a58696d78c3f,
0xa8ced4940054923a32186044527ef02a5244f56a0ff1825894acc069b8150425991ea33b52300044,
0xa09db498009671203e47a8ced3b4001228c86181490452a53d5a83fc6096252b301a6e0541096647,
0x5b9d173d6aacc9862c008f6468a96e0013c501d18f6468b967000280aac0b32e67587568d270027a,
0x2603f242b312c0948c00861817ac4527f7b49e5481f180fc05634530c66e62dfe00259ddd8d00167,
0x8fe2e8c80068da6d1195661ac415270012339d267fa8c05f7a6342a9852786cfc4f563540494be71,
0x1140d61e32bc0fc025504beb424232001d697632540fcb01dd0a1a9b8a827e02b8b26c8c8007476e,
0x8ca8c861811149fc60edbc77b81dd699654b022577428bda8209221ad632000170477a12d8dc28b9,
0x25504beb42436a002dfb882bda000861811149fc62c081ddd952dfb88d40aee68e00028d3b750db,
0x6a5fc7e256c40171168c861818c80076df59eb6e001d697638a3017de84b6340d352e6da1ddb00fc,
0xa19a1d5dbb5923002794fa26995d6dc000db9a97f1f895b1005c45a32186076f00232da93e98f6e,
0x896f386ec077428da282b9a2cdc4005af7036f6f39d23499354495d8628c05c116370a0aa617e2e6,
0x1632001e30fd238ca71c5e0795373a32186049fbc5d69763828f71751230004b03773001d697665,
0x8c8006a768b9b5c8b32a7e8d2a1689206850021827ec077768b9a2c498289518d81c530c66ec618b,
0x95b0805c530c66ea318b016320013b8ca320021b2956358c0075a5d8ca8c05d8ddc607a15db776cf,
0x6a6df8c96bdc0e7dc5fc498287f98da301739c0095b0805dfea337100368b9b5c8b27975232dbdfc,
0x8fe14010003c0539b98b48c0028d267502a634170c66ea30ad2b40048d6d7ac4558ef075a5db01dd,
0xc62e40fc0548e569658d7f2127f9c534cd84f1230004c0112f4ad3c851189b5fe000d37022275404,
0x22a889c08a8007ac45c603f01e718c8d3011c5b7c004f14059d2f4620e9b63200218605eb1149f,
0x9aedf5b5e30ff0adcf1730e7532a5b7e74a8a92f540c2241c2ae20e3366d999c04a4c20034a8ff4a,
0x605180037adce71d2a2a4bd507464c83a6d9991833400752f681d23a328705c11dea569658d7f212,
0xaedcf4f164789230037a12c3f01e718ca2a8fe72745230016d78c3f4628c05e567f26b334cd00218,
0x7461827e76b7ae48aabe542620be08c22757f0ad00256635fc9ad23a32183b4050fdfe9318b9b842,
0x39dd8dd25e982c10addeb8ac36a460898dc895a01a6472b74b308cd7ac4548cf005cf414e6ea324c,
0x1126e9c46991c420565904131a30ea1240d868a5c496d7365c9025a844c2001e4535498be1e7a125,
0x97d2fa321748c00da2e639c009724096a113340076374978c22b942d8cc2000dc465a0595d4d82c8,
0x85c4c8f58b002635492d7e351680eac28e71126e9c41596523295632a492541810016d734923361a,
0x1eb114a558f187358b05c53a323d862175618b002596361262e8c97ce7dd93ba158b00218a8d58,
0x33409737188380005e8c861304920939f5c8b20e7f2587e956c70d10a68a490004ed26d4433c7e0e,
0x976f381d8b5b52495a596360e8c8e711271c5d2348c002213bd476d55a32002184c15c8243d85eb4,
0x19b655af4010000346d15981b4761cd4f49000705bf3f4fd002ef752c4afec876e256a6e2605d6,
0x605fc961f97ea0b559c23d211c95810032a8095d64108604009598d7f0734996f0014f5bd4b44d13,
0x471a0567513080081e09855817ac452956314f18561cd85e3d604005b55c0f617ad009c61cd9025a,
0x309235af70752c4afec876e25899a940346d15981b5135bc17a32184c181952f3bd87375a8254b4b,
0xca8bad4409ad5a0ac46260400549592eb51680693aa47c286224ead48c00535498be1e7a2d486d3d,
0x59d810015c0f61748dd6605fc961fa558ba3d1a0dd8d1952a9825230015d641085227b5320644556,
0x4ea2f87ad4b221b04e264c28048deb114a514d5885e3d605fc49b690c66edb12300308c40319b9cd,
0x522e1b2c8a1d76312253f5af00260996c5072262968049831da66edb24c05025a1eb50698b00218,
0x2a66e94a4c4f00c815cfacdaf001afb52d3050152a66e930447858f63c0086ca53ed757864c8f646,
0x9565bc698b7595232d8f6be1b294fb4f14059e6e9c4a94451b36d800c609c118b002d4b4e1e05015,
0x7e9565f0f468230346800c66ecbc44b4e1b04ca5af9812fe4c7281446ac85e4ba24ea9468005f9fa,
0x7686c9198b001e14364c8f6465e4148bac85d8ba262a9acc930271862c007ac4514d8b7f258c2310,
0x3f4d6312a15d439979d606ab51b0007f2587e9565f0f46823034729c94442444fb4e1bd996762dca,
0x7a1344697d105e762d7e641fa446559631a5318613de18be1e93246b52c83b86c86c600962568287,
0x53cfd39f6898751330d554a8e3491a000159b84410d743f4005af7075201b12bf76def6a5f848e8c,
0x8783db887650d4f48cfd102b4acc9d4680039f68984cc356a048c007a3664d1284261e5fae21d943,
0x89ea163c00878a76198b001524b4f4d45a048c004ed1ab521e4e9284680086d1aa32184e9305722f,
0x100fd39f5c7f3087d87d9c11a00218a31e8d997d3f44162ee239f5c3522c7f2587e956c70d192829,
0x7e1fc605810011a48dd697665b161b63d344e930571e887a25a32e20f47650d4f1ba2dba209ad009,
0x9c4b724ef25e60848c00b88e71db5c50d4f7f22dc21f61f67063c004d13a561e887a8c39e17d723d,
0x3491a0013a4a1810012375a5d98265b161b294fd36d818628c63e1e949768161dd423dc61cd59d3c,
0x7bda940346d15981b51a7ac4514d234ed8187ad4b8a1b294763f54353ce7da261357513315255a8e,
0xbb5d69762c878159b9a09493a11043030ec81618ace8c7a17b79d8b14ebe73d6e1b000752c4afddb,
0x86ca53f4bb002524e9778621b88e8cb79e80bd555eebe8244188b0e6fcbb2ec001b11a539429e6ef,
0x46a1e4ea18a31e862d7b2ec00b52e286c131d8fd50d4f101f61f6aa9c22d468007ac539d8bb87ad4,
0x566e7bd0002c4410f46d15981b4bbc21fc6230487ad486cfd544a5103668268cad0062ec000ccbb,
0x4c15c2743dad123000153f66e103661128c546180193aaceb42751a0026750a0175363d82c4afda9,
0x95e0682e55963061e5fc7ce6b9c22d130007453c769d36fdaf0023d9d9d163c0010366aca8c8613a,
0xa544c002256be4c13f1b0bb1f24c9dc62b2025af0010b5e90b001344e95c7a225a3217131af96a40,
0x401ef898601a647d1a7cd14f43c26e661311b4714fd4748c4c8628ca1de85f44179d0b6be528560a,
0x7353c591e26bc00131eb14ca53f6c10aec3898699f24c3c26e746be1300046ac6b05de0ada9b76c3,
0x4fd43375ca002ecb8e1b04c4c87a524ea058628c7a3506bca5d984c0017629e1d5f5eb114538f718,
0x7637497a602ecdc6804c75363d82c4afda940346d15981b5ca78a1b3f51a2944c002deb906e78800,
0x9493a816b4825512eec10aec31a647a920f2ec001126e144f2a90bb0021e9493a861541b00005c6c,
0x52206469545713081209ad154000fd816b3ad0982755155000952ea0a91a0026ec5c4223ebb3f400,
0x82c2a9ea8176a0e00277ba5ef82c00aceb4275e200360b05de0ada9b76c37be266fe7c76b4b7f27b,
0x8169782dde0ac2a9e9a9b0def89aea9f1e082c004d15c4c37778a040f67ba31cd12a711100bc6207,
0x3ed113f40082c449b851a5c39c1dde0ac2a9e9a9b0def899bf9f1da7f27b520fd81a0b0015178857,
0x83a18a320b75363afec86a5ef899bf7694c9ed48818fd1100b547187888f2ec009c4fd036017f32a,
0x522064457ecab294d55602f51b99a00a8696362f94aa4848bb001d8dd25e980dc755a0cd0bb8bd54,
0x75a5d98151aaf5c39c449b82307e473f4002ed6bdc201752c4afec876e266a6807f282641e15327b,
0x76874531e10025d9806e356e8a5e0515e0f91eb3544239b898550009493a60605861fcad28c99c4a,
0xb8900d1b456606d1d94353d54604fd7f37499cbb0022f895e17565d357774d2185528c550006fdc0,
0x1b2524e81491ea483d54000bbb506c7a18b5f4fd0021b1021ad98cd1b0bbbbdd4b12bfb21ef76da9,
0x6a6e27f0300d267c677475a5d0af5c9b1e100247a920f62c007aca52a5745426211271820a90021e,
0xc649c003705add4afec876e261a5a9c99fc2ec00114092ed86aceb4272095e49c002ef605d4afddb,
0x844001a4f29bac382c2bb060e0004410d7482c009493a8158b7849c2edd8978dc68069b0c300d02b,
0x401ef89a25183469f287d15fc178c86626b4686d728718b60f51e973567d84d9e8325bc683b92835,
0x1b44272947b61318b4d584ceacba0e002e384611002c1c1e0b888009529783e17001de0ada9b76c3,
0x838003f4a53f40083a4785c39889de0ac2a9e9a9b0d0089b46a0b457f1989ac71845d4d82c482e6e,
0x4471753093249792ec0026091ace11000bbc9a473aa171cd4f52e3184f2e2ec0076374978dc6820e,
0x67a70cba0c96df30bb1a0ef0606a07ad6a22ea09c7d11001525d4bb11409846711268c7a17d5f841,
0x18346a0a87d17696606db60bb75a5d98111ddea185e475f869359a02ec001cc2853d4bba23135e13,
0x8c6132fe2e67a705227b831f381b06444008620edc16b75201b12bfb21ef76e26895a9a01007f1f8,
0xdc16b75201b12bfb21ef76e26895a9a01007f346a095dd1769421985013c1b56f4a6d853d4b6fdc0,
0x445d8978dc0e6227782b0aa7a6a6c37be26896827f05e46a099c67582cba32b60aa709b8c262ec00,
0x3c66ec660b0ae61d80e7d70cc7f13b13000354899859e84e164e5478424533c89000bb4d1584c18d,
0x8bcfd2eeef752c4afddb6a6e240346d15981b476b614353c8995377a5ea14d2150a60f9164754434,
0x326e07cbb0017682e712af175413c248ad003596049c0025955089000ad3084c95a59552d486c9c,
0xb1f49308002ef7499d425de012ec0027142bb54e75a5d98357680ec19ec20a2c0d40ad102abaceb1,
0x7f067a19a08288ba78c2000bb86cc227142539d6d5e5db01a00a067b08bb001d8dd25e509d460763,
0x2ecb91d4d8ec76a6de78028b80ca0016bdc201752bfb1ddb6a5f83097e7ea58c681b0e65e30800,
0xa90bb06092b6b41004c001d4d8f60b1da92b5e008440b82b3ad2b10a80c9ba0983f073c951d34fd,
0x2ec001324e9461e1b2524e94d7a218815e4224bb309d8dd25e980dc680ca86f503f6ee19cf4b0931,
0xb81000cc2ad1b19d15981b473b614f52e31375f39c273858bb000673c26eb082ab060b110432917b,
0x9bb073c851d3511000671f2c23f400b7828b82c219cc2000ca86d2c8628b7a0bbbb9d4d8ec4afda9,
0x4410d6a515e37a2419ca8b8535263d400026e9c707d4839a2f087a09a4e12900218a2de851444,
0xd8ddeb04fd9f14a899114a44450145875e857e8b2ec009ba714a7520cdf4a2f197a0be4e2eb82529,
0x2f036dd69942a8992650c00111405161d7a15fa2d40001d8dd25e980dc680bb7914186e23b90c2,
0x2a0c6619b828b01d6bc2de76ebf79140550009dddba02268c265681d630ae4308009eae076d48,
0x309549eac2521db19e036a5a017a58dd88bc21fa54af0a34953824a2055b7a28bd4a6e03006acd5b,
0x8a5e107080d98e26b0f600922651b5311b001e45056686c3fbc0449bb0f058ef312955a8004b21b,
0x22ce092a805aac4afec71b424b62a946c9711091c22d30c473d432f52f1c1e60c6791b0026eca431,
0xbf605d416a7ea58c681b5a8005f3555a80080f6e6a5007e1fc96346a19fad15565f1983d1a0dda30,
0x6a5007e1245a84410d455557b804415f3587ea5896ea90ed6f002c6b4cdb86c2a98541b982880630,
0x5062699601b55d608a5e5d74d3bcbb0016f791415161b11143986f00a1d6b0143002c4afec776c24,
0x8a5e981ca52dd62f2fc308002ed6bdc1d456e18a2de846d487d1439b8319dcdbc1cc276c1686e80,
0x976c00a11b000319dcdbc65db6a500d1b4566073309e45054586f4e98428bf2c0758c2002c4b1c6d,
0x10758c3aa97ccdf9c29684cc2000dbb182a986e6d73517e1567ea58c681b50c005054586c44bc1d6,
0x539484edd40ccc29b91b792c4afec776c246a500d1b45660731b6d853d4b8c4d750c4410d555ecf3,
0x9b8ef058d79eac276c2297a606a74d7585ec3d2da18c335c000c677c1ddbd36610a2fcb01d635c00,
0x817502b440aceabac40c9b81f30800d65e45054559a1b0fcd7bc1d6d5e5db01a00a067b08d700044,
0x19ec235c008628b7a0c235d4275b5797660680fd3b0676a6c2401f40a2c086d41792ddb8eed492fd,
0x27ab094876c67d65a9681e417b5754af04b4e0929409b881d4a8656c005094e75b57976c068028,
0x985f8b92aa8a35192895b108d793155026e0e752c428b0fde8598c20025db0028838007e1fcc416f,
0x4e14537de4a7ec41bc6d52d5b000c24b21b35dd456c335527736ddb6a680839d654ade4b6670a02f,
0x515e4806c45dc6d86d4b72ade2f15b0012c86ede0a2e43388692b07c54440ec3ca3459aa006a2de8,
0x763749792d99d42753636a500d1b456615bb0948780bb000330a8739df19b055b8628bd69e8c1c44,
0x780008628b7a15b56c00b834978000b07074444410de45eeec86ca48895b0036352349308002ecc2,
0x86cca7914085000508dc6815b4b21b329e45015b002c230942371a0781deb070756d2c86cca79140,
0x4244179c4f5df4fd624c88f6cba5cf816b444400371a0852184468b791e83297b86ca4888ca0012c,
0x781f40aac1c1c4410d5bd8da93292d99df8c69fa4461433a4a0b03bc54ca00218a2de8051455557b,
0xafde4502e79ba71d4a09a2d387a111000390aa77c1ddbb7828b9351b11e450111001d8dd25e98039,
0xc6911002bf79140b9e6e9c7528268b4e1e8780009eac2521db179a956c007d20e88d1198428b79db,
0x53ac083a2c776c2681a9d2de0001d456df4839d688d52bc263445e076da9b79fc7e028985350e5fa,
0xb020e776c26a74b8880086f62505e4bb4ad102b20326ec5c1f23eab850004b21b4453edc27975a5d,
0x6a6c440346d15981cc6d53d4bb623184d9e9c20c7cf068f4004fb7051a7975a5d9814e8b1a03ae14,
0x7f1f8d19245ab451126e660511cc6da554bb60cb96e138319e490009760e0a21b04b62b3d4176de4,
0x254eac484c001a9b79f80a2610e42ac6b077e84446d7c8056a0014179201b1ebfb11775d5db6a500,
0x8628b7a01491e227515b7d23d7595298d2486e23bc16a76ebf792e75991b8143fc5f05029f8acd9d,
0x6029525608437123a8e870e4c7148a73e662ec00cfb40d074349c4c7b24e9461e2ee56965fb329e0,
0x2ec009debfc142a985e47e14d505665151b9ba717d2238ade3c5c160c45195ae7028417ee05826b3,
0x22424aa49b82535a88d63280083af02eddb6a6de5aa580a2617eae40aa808c12d8da289297c3834e
]

private def ch_2_1 : List Nat := [
0x6a5f8328449bb17c3c1614762d365e04a59088bb000db50c2a986e60a0d192b0389e05d4317c6097,
0xca1104382d7b2911b0026ec5c1608a59d88123280054a632ee1b505e4806c7afec45dd7576def,
0x25d51490002edd6976608382886ecf505db791a9b1ec446cdb50c2ab9b57d71357e1fa9631a06cbb,
0x98c9b806a95dd7509897c265232e0aa796a001d6742ae4925281609acc475d986290996016a0009a,
0x792c57595298d0e7e97c780005aaf0b4dd6981e408a6e5354525d6a0021b505e4b12c608a6e5a952,
0xb094856f0895a5876e86091a95aa13110437817b86ca482ca40026e9c4229809b7595284c0051555,
0x25eae26c9a610bb00044030bb7a28b01ab325494c60bb001e0515a9791dbafcbb00218a2de82ee7a,
0xc23100c60e9ddd676e636a5f82900036ef0551d6982c208954000bb36ef0551d6742c25230809110,
0x5689a14508c4a95394e370dc52288761cbb001d42913a4b21b44656960bb9ba7155352a2de84e09a,
0x7245a43400742b2acd1e710eb5598e484b92e4005026e9c7170c432d4a5691e8b7ede8105664e145,
0x22b122550dacee78148a000e57112247980ace083a24c715c273c8a9988a0009526ab36011e435cb,
0x96647028417ece62e4b9000bb8628b7a166515e31126e9c7170c4321465696647028417ee952e552,
0x5980a105e3acd5a24204906628a8bb00218a2de8599452e49724718acc0a2e4009ba71c5c310ca56,
0x1558f78e7e9ee782fcbb00031084f3ac8557158f1d1e39f90d00256c480f91c34c243b076a93a000,
0x3e8b598415690838dc3169bf7007421d871680025f182ee8b57e1d11eb30f55a8190dc480f91c32,
0x26e9c4310ca4703f122696182099a124077c74001454e0bb9ba71c5c310ca5691c9a82712396e7,
0xaa5080009a5860826684901df3a000c63123a00f91c321558f78cbb822064dce30027e9ee782fcbb,
0x2f40095a5906dfb38c973a10896f09cb42c0d351c020784b0ba5429a28af4dcbd319c12bc000743b,
0x7a28b57e1d11eb30f4742bc31086b21558f78cbb2f70b81933510bf2d5bf154007c83055b2fc6cea,
0xd400aa18310926e06491ad555d84f3342b2a58141540083ac97914d505f48ae2322af07422c2e45a,
0xd72d67e0754ec5586d2c506184a1e48068bafd777a1d08b11bb3b513324a558377c8d2cb70b06e56,
0xaac1c1c162185a86f6250761792c71d000b7ae40a05a000a468da676e779e872c142a97a61b6c28,
0xaac25215bc225619cda47c9ab91388ae0771af53bc550028b1d14856f08a189b4c4c3d6b0f1d000,
0x82099a067b901da1d00073855d8dd29ba716a5a3c5dd47637497a601d218d493a4b360b061b88de4,
0xc1f5b9783929000d495f874471d308265de6a48a1d000b075b2640068ee01788a0009526ab30f561,
0x3ae591d00017888698b9003708c1a62bc0022b08269387a28bd4ad3790741d000291de6a48a22800,
0x742372bd6053971792d3d481691e8bd4de8c5d380284126ab3ac95ac211d7ed912ad7b144b9710ec,
0x380bb5310f2cdc0378d860cad001cd24aa66004f2ec00398e45571224cab0013a4b21b1d13e51a79,
0x3acad2b400505718dcb3001ef2ae957120344269bf41f81609acea85440a11e272db17c44ad0e2a2,
0x2b4eb80dc42ac00982c0328bd002b302b0d7c8ad75a60aac1f2ec0069a693525d9842206e59aa82b,
0x7ecab001d684e60966c0850122ec00976aa086593acad00308291fb2ec8fc5c0aac8bd085d6964ab,
0x2b656224b96a4ab774ab000229802175aaa69a2c2b4002ac9a47d55144bb698d4976aa2b421959c4,
0x1e4bb2ee86f6226f174c49342cbd00374740ad69a7c368bb0013e51a79740af538b3792ed05a47,
0x77ae03c09b4c4bf792ec86d0b26a09948740014d514ef36516718bf00307264162f54d514efd34bd,
0x8dd2c8148f94b1847c8a002488ea04228009ba711d218a2de82ac8a95b0808a5e980212ed42370bd,
0x7d4729b0a70027a1d074001d24fa79740af2cd4e792ed11043032b301a8b7a17b104a779c8a77d91,
0xa574d97a61072658b1d6698bd000ab9862c9b1fc7d5a92ec000e42ac1cab000ad958a42e5a91d02a,
0x839d668da61c8a70015524e09c5e520289a3ceb2c402f7defba561b0ea61b022c759a631800144c4,
0x69b01d7e309f0bb0013e9e5d02bcb3539e4bb75205a8b7a0a7b08bb95a860c677c1def318bd4b21b,
0x53541699f486dd889a5e9805a0a8ab95a23c1c994a433d481691f19a2cbe7a2eb5160fd34bd00374,
0x7a12cc5c9355451d3474000a42e5de6a4a400031088f097899373522fe8b7a0c6002ee9f14a79230,
0x5549382717bef620bc2f00051d34b9000742f4a495831088c697a60c1c9979021d4816bb28b86f62,
0x580024dd89782a2acdc9de56c1ec13c35205a8b7a0bf791efbb21b0bd2c2e42f001a36987224c00,
0x2ed421d2c20beeeb6e7c529e47625e982308994d5042a2ae5686e23c1ec116b5205929a2cb97a145,
0xb04151680068da6d8f018c27c154002246c055e8b4e1bd43642edaf297660bc009445522a6e9c4a7,
0x95a5962c39787077782ba0ac38985500360b06ef9f02b89ac322800169d824c551d0009782a2ae56,
0x6a6e27f09e13eb3a30401244f0013142ca7001e8d997d5e5e713e08a966d77c4f000557625e22815,
0x7f37429c9eacc4012579a3208485e89b5eb79d7d2e4000e4c8979a97602369ac3b70752e40077832,
0x5e71748492590bd001a968dfcd826727ab3100085e71748492590bd0025662cb9c1dde0c9a968ee2,
0x9826508c550002fb521b1d27a154b905c15a30bddd0bb68ddb0bc0029c9bc20bdd8eef27ab310008,
0x24dd4afddb6a4bd54a6326d6f2fc00741d6982ab1564707cbd001a324e7a76c93002ef9e4af2e400,
0x928ea0e627b99c61442f000d63864aa8a27360002f5a3699dd76c75b58ca002ed2e415224c6001ce,
0x898bf0026e9c6090bcc6738bfc5d2881d6b556015f8ca548d8699d4afddb6a5fa7e25896f0ac3c3b,
0x279fc961567e8e80006cd4047c6186114e40015298d6f02c9bbc2b4024e30001536ec60c422a0ad5,
0x24ce824c004faed2e5d0032b33ac00739d4afddb6a4e3741d6d5eb3ad2c58261b54444b98e4da16b,
0x5d680a08440aae6386a98249e484f93cc00741d698265aceb4aaec5180e427a875581a7eb1a3a000,
0x7e30a3a1523a8f31b1e85f9fa9565896c1491c610ee4a83ea989dc6824d83cc00b52c886cfb898ba,
0x7b2524e94d816187902f748eb738934a16b804f368da676c759de7ab582a9842805800752bf76da9,
0x3580068da60bc2f000c63ae6e24c004a1db5ac75b2ad68046c775e85497e3864a35a27a842f00016,
0x5d687112c63cead06859c69357e8f300209279213e4f30026e9c7172fc9e226b3b50400221b1268c,
0x3a1523a8d63cc6c7a17e7ea5596f1a0524732e0fa560d554d8112e6718850bc00b52c886cfb180ba,
0xb160986ce45444432ce7d71fc5be5826dfa558cb0016b7e0e832c004a16b8042f752bf76da97e30a,
0x69b6e76e7798f5c985dd0aed60bc00752bf76da932e6e9c4bd54a6326d6f32c0038dd075a5daceb4,
0x24892001ced8f176a5a381f74d81551441595a592258b322d4c1e1b29ca913c4f000937382f32da3,
0x5586b4ca586d7611c00b0c2307247a1e0f82a9524c00bb14286ca727ab3100495e68c4840859317,
0x226d486ca72a49e5f6b310440a304905800249d0dd2b368da677b0711eef370759789311c0022447,
0x95377146155542f00016939ec9493a53605861e40bdd29ba718244773b6313f1768d2881f74d8015,
0x966bfb22250bcab0e7070aee237226a085e11e0946af67bc470015129d191449b71b123a84700297,
0x9b024a7788c80005e322eac1e250aec324c005953d4644f001ced8da968f74763607525e05656,
0x3c013276b23d9c647934571e80f68c16800816094c0e4000c832e094c092860c80025416b0824ccb,
0xdd1d8978dc13c5a77b07b041595a590e42f168006a6dd7bcc83925432c5a1149b0340924e5629d31,
0x824e44c151ace1885d1927817a31e8a85823485a0004f7bc93824e44c0928609200254ba87224c00,
0x7622697ac32282b05656967070e42f0bc00169a3699de9dcdc1d65e986c3d6c2389647249d02ee54,
0x17a25bd85a000a373b63c5da381f747625e952c12b8740ae82b0e2611c00b521b11eef16a7c8c1a6,
0x118d35b9c075492001df4556e4f08a001ced8f73c5da968e8c81dd87525e46254b04451d02bc22c3,
0xfc075b68c7ac45860052498d14c8a5918c5b92073eb3248001d3087f09214dfe966a3848920008a,
0x81937118002ec4698915118008a96e911df2ec00c5c3f5b44532f0d7c4ae00096252b324c0081f17,
0x982c1372237782bb91a9b0cae89893118460000d12c072ec00861180143d7ac453b70814dfc11a08,
0x69ad9778dc1d48897a23b2ec308eea7c70d2589424eb2014783b4533c24c715df21dc3118007625e,
0x73d8cacd20010001d004c2078010005913c454870024c229c359087755c01e00095074c20a4119a3,
0x3722377ae46a4920100068da6b65de3707597a6188ecbc32c308c9209e8a3853110804634539308a,
0x7a12511c5a2ee8c861187ac4527c04dd1a3779ddb2c040014213c4681f170fc0521c047625e982c1,
0x26e9c4bba32184609f0bcbd75a5d016381180068da67762c986ccb2c2b0bc0074a6e9c42f79149,
0x11c3fda9a68b2aa04c5aa337a3f12f540900fc004609f168005b56311c000bdd6976c08b1dd39c2f,
0xdbcdb5ae4211b6a68da676ddd8b261b582b118002e53e9e5e4740af525e8494460be1b4f611262b3,
0x8155c48c905d08700044260e7acb5c04e567f078001a3699dbdba77d7261b282b1d000791497a125,
0x2a40b82c06c6366a301715e56a5c5e22ae8ba8281e000816074d08a0035cd5dfc5be569504505c13,
0x7884aa30061e0007f16f9609b7e95621c00ad2ae094785acba7f258559fa1e0001e1514f5ef21ce7,
0x76da91e26e9c7172f4872296bd726c952e239c2b05656c1c39118001e0875af5c39ca91120b54766,
0x1141738c0bbc21b1d1e8a32180f55c0fc0052534804915d474001d011ad486c74759d497665afe25,
0x250007901116a8c248005d5514f50e1e0008153047215718460003f7384698f6e6a5fc5bc8795a71,
0x16a8c05ca23f12f54090118006a5f8c28ea24ac4b20948991ca0959d46e61182a950460012d39f51,
0xb52f0791497a1251200011ad4bc1e4018485268c7a0460021b1d1e81e044244db4c04676ebf79047,
0x4c0f386040000e1d46a9564498628c27c0052607952f606d43c69357e892001e412e8c8605a1d000,
0x1d411ab302440c60081d2c4b22bfb1a2576da9251f82ea26c2b10a08ea24a0127ee67182a3a654,
0x36c4068da676c467914911de81d04502518846b3a315c05ca2240fc54040002ca1d42b4b6ced4446,
0x3a7517185a0021885cd60e66181428c0c74001a3699db1185a001e42ed497a28c8605a11c0011098,
0x7a04aa304a000db169d4afec4b22c676e2508e476a4942fe567e226c3f0aa08ea249ef804744c15d,
0x76e256a5f8c3f0a0e65e3a82306e470404a249ef805c6d452d89874a087400149bda07248004d130,
0x1d4c00ca474b494526f981c32002017dcfb711df484e533712868095e52f7891d25000752bfb12c8,
0x894400015298c4886c781026e9c71711c5a2a45105656966971d1a3699db9de7ac16ca0aa610a1f8,
0x5745a001a3699db9eacac2c2a1d429b393ba24cc12000101a376ddd9decabe4c011c00751d6996f3,
0x36eb3570e40f68c05e5663448751d697665afec4ab9db6a45ab98e70aa26a0844002322e95644b6d,
0x577184744557048002b3788ca9b89854448001e86368c05c47001494f5e811e07c5f181109884445,
0xacde22f66e2615125000952e80a0740015d4755c560a516800b98e75ae26806820ab69950488148a,
0xa95703d8104aa327105e5f9640b10e1ac62783360776874a0443002051d282c12264253b27c00,
0x7a190297675628c0f448001d475a5d996bfb122576def2509f4d1e810cdb1235c8b201a085ada443,
0x16800d44cc929560df6d7cb2d7a30b06e56104319b97d245eb295742d5d1241c092cde0dc004d05a,
0x4886205953020dece2a59077d1d4cc5a9ba71c5c15964413368c868490dc0082c0b86b1890206,
0x8b2257e2010deb3ad1e24c151860989bb1708c3191c9607ce6aa1c4330e5b3b122a40d5f68c10437,
0x21884671a30bb10c0025898c5c41002d486c4410da3699db9de7ac16ca7dc750ae5e9853bb735c,
0x22b18115185b55ca31e38109005ca2906623f22ab00480026e9c4e412840461a3115db9e8ed0c444,
0x4616d57047a31e38109005ca2988fcb020e776828982f1000068da676dddb58750acc0986dcbe625,
0x996c08384477682110009504722918c6045120008982f110004f441acc4311048758409948ac6045,
0x571e381090d2a628a83d001180f5eb117183b43114d8f8a92b59e2e702462ddd3af8920843d001d6,
0x111a369ada76ddd9ead6b002a9847588edc0f66e9c4312ee8c460ed1143d0003da3017de84b1156d,
0x1203d112188144368da676ddd9ead60aa611d7004ef51db5560c800ad0932ef18a30454604500048,
0xcc331ccb333e03e130168be1e945ec0103f0c8b928de4010007383274037791497a12536c4086c45,
0x8ae4a97661b34d088d5564def1c2770dc0067d9683e4788e2099425ad4320022f65a238966505800,
0x2244000374d743e0fc00d0527d0c3e0014e9f23065f74dc03d0021b05a524e94d792d41b1e80ca27,
0xac2d0e83cc5445001976536376e7a54a637d4e18058811000b75ef64dad8d04300233871b4b5054,
0xfc409e4490013e508fa370e12aace29cd0124001167c2a854b0489a902b1a6c31200089a1fb0e87,
0x509d829e5e3dcdc6804a00265ad42512400125a01293e509d89784812000dd03d9e440128001243d,
0x1b014062557be289a8547a1990959d82abd20e88a888d094004f94229cfa8c0f77b66f12c007593e,
0x14c0065d94d8ddb98ded8077c4a06c1d6ca13000129976503e12c3d774a60fdedb52c951a795ac89,
0x667197c48a001a06c90120c0098e6776119979b237074000637df1616800752bf7bddb6659a6b4fe,
0x1799a1780095a5805df9a3199860c07c530c647f1fc00d8dd89799a0acdc7e0864b71a33a4a7e42d,
0x9631a06c920028c05c57dae565455606cc0db599b385a14457001494f4c0666f97e655848900036e,
0xa7128f462c9600339cec948be524ea1889e4592a0f67048828480019f20c94001976507524c00,
0x64e8d8d03ba38a31b46f51d2a71db54184a0019b6b90728c00685986cd02288008559f89cd09289f,
0x65883128009493a535e4122e327d5129c4a25a479f20f10d9c67dde2027782a272164ac57197bc3c,
0x83c3bd8a8ec35f21be6c51cdd4a9736d506120008be25658a40013e509d897a60371a02884a8bd9f,
0x120432e6ed31a6eb8ddd2246c02c9fb001704c7c9e951c21ef66593828948828889ca39164a1246d,
0x8a0c09de8076c6f001e414ebf64def12800129d60f7749766551a79dc22c680a2292524e94d861e4,
0x76d9a295996b4fe2a400301f130719294009de7a2402b984282400011e8c2ed0896f097e42d92999,
0x995e867d96b0ed5b21d620c7f1d05e228a94c21811e8c1bc902ed3576d0896d9a7e8470021595090,
0x40005d55230046664511705a118005253d240c09519984a557e448000487504a535494f62f878a4,
0xb202b97a611206311a2c15e184d1303da471359d7e0927e5fa55b51b38109bb160181ba701a206a8,
0x89c250940076c4cd79dd29ad64a093118008be1e2919f65ac324e6a7b5ffbe14e4ed92df36376e77,
0x79046095424fa303e8dc2a9edb3a6f27c5412d8b040000f5dd0ff569e6c08cc406aa1583e4591e20,
0x1c56c0fc005093e2b1de3e8dc9dece7bc9f664a7828f4a199d220250004765d940f8109493a53618,
0x22022c599d0b8f4af6289164a83c3b67f150fda1660404199b6b8ff094006c5c73fc40000a34146d,
0x35c438703f001976503e0943d1c8d49ea61b09ef368246659351a797de0a881e98ce1ca1a69b341b,
0x92a0f6720aa18390ec40b0867bb94a2a0250019f6588310c000a833c54400003dd5f7468279dc0fd,
0x861e4094466536376e779e89c0aa6124c28b5810001d412846000250fd424f9d8978dc6804389e45,
0x7fde5b24317e6bf86d2c506187de8b7a57c5585cc585a3a9b40dc000dc1093a51878891b2524e94d,
0x4034664d96cef39d0743d15986ad0411c0065d940fb6376e779e82a7d25e9859964f5c0a1fb95a58,
0xd31e598c4a00341d0f456604865a2383ac256e56198480022b9762364dab41048002bfb15db88d9a,
0x8ae5d88dd664e637d27ab094856e5676e0319d9a403466d0481200067d9688e0eb095b9586613000,
0x7625e9814288cdc65ae48ac4600037750465061b11c487625e9822364f3b7d339b08c20dc001284c,
0x7d1ef9e8480021b1193e9e5d68de5d8b1b28ac46001d811a60ce623cec460013e9e7702cc4700374,
0xb08b61995167cd092a27118001192c505e4121997ee560fd424f9d8978dc10e273664a544df0fc00,
0x1228b665937ee56094464f9469e43d775e98b2611cafd9a6c20acb6bec25003012b0fa3725eb3872,
0x3e8dc98472d7e2bb099f6586695a23221fb9a1b07fc040013e9e6378b25d6aa23118004b141861e4,
0x760944fa798b01000001008038e63cd1f4801335cfb37d00107b24e9461e0dc3f65d940f82511b01,
0x10e2028a2791449095ef1227a9498b1f20f66900be9041d9b56247d0dc00cf5ba0940088e5d9822b,
0x160db0e8805c1862c4a0033d6e99a3f846002779e82a0fc004fa79dc03daf1d69762c2ce344b1a0,
0x4b1418822791448aa04a04000664461180094a0f671f7828467be77c143f939de0ac709fedd54626,
0x558707e8d29b0370015298c7880470979b45dc5c3a8f7c598b0c437000100df747625e508dc10e2f,
0x122779eaa894a0f671f782b050143775a5dad449b3d8b0a1dd9382405e8e66ad2a202734061c4d51,
0x9469406043000a4302d012800384f7a519d05e56965fc8497e360430022f4b141882279164a14def,
0x9641884814a6c1800043535492907e84a55b42c37e5db0619aa469423443001ef806771297738443,
0x25215371304b60f914ce0dc000dd9f93c94855305462083e47125d654a6310c48504a41fad5b0c66,
0x89e4514def12277aa03f93a520ac7083ed05459c835f7828fec15776d0051a68862c170600067e4f,
0xc93a4e1f49ea129565976df91999ab09fa05d56a46942341000018dd1d8d8e5e668378bd2c50620,
0x40200e398f347d2004cd73ecdf40ce33a0fb3bcf046041d40601688e5d9822b7619f93c94d7215,
0xad6ab2e8954b7088a1fca081800215059388820f91c490580084a55965f919ac205e91a508d05800,
0xa7c492365b0e29510c007c607c3706c38957e82ead31cc2a28016920dc00a52912343200205882a8,
0x386a912800d4443b1043001fb963087e5454e0979c609118000ca099c43751497c21fc49a288864a,
0x4b7518a24ab10e0796e0060009c44a4b75110ec404437c294525f087f1268a221aa29201437000ba,
0x61a01aab50de827f0f495818002268852d0dc000581811837825380c9f181f0dc180d939fac7230,
0x612917c60701e71c349714c001aab5132260dc5100242a09fc3d256130008d221580370015298df8,
0x8d0376f560ad44991e1c13695396c0b168fa481e1b9e530e6cc285382709ae87754d3233c5300138,
0x4c8cf14400118515585789a340dc535804991e1539538612129671b3bc3700242a09fa7f25815c00,
0x83f08559fb15e958d01e96dbd7ea1c9b2c0b146e1445382584a44b62eec20dc00c26ba1dc5300153,
0x95956c20170589518c4610c32582091281600205882ab18c00680a20de05882a8aaeb5126472546a,
0xd726cdcad3680a2b00051a8531ba9214418000487d27a76d9a400180df5c8b1f8a0857d5e037f24e,
0x6f6373fb2d0dc004e20983671c24339eb08119db0b89525df766900c2aaead0fe091ba5f2c27e80b,
0xa5b09826a20df5c10c6a3459db12d23f9e50a1bab3ddb05800549568b1facb443001a01a95255850,
0x824d1a5037001e5d9418000166a1fb95a587e4188806382ab5126472568d0920fc201c078380ce93,
0x76ecf10c007e1fa96f1a07a958345c6101e0006a2e99d4a061db8186e9ef9eacf0cc2893b09b4817,
0x14d9a0796b909288d1bd8705493a51d3016002010781e001dd76ecf14c00d72010dd525581e669dd,
0x4d5fa96f13231f1554430024f6962397660995d8894164e94d882b51264762e0f090436806a54956,
0xc212d7f1fb3dd35a55fa96c3c198004e94d816279164a7be77aa20f1c02b18ad04b4601a69562cf4,
0x41067796c41b5721d86cbfb651300089a1fb206c00341d0db8d14670020589e4592aafaa20f25462,
0x4a1bc1a647816277dea8189357cb137e5558260dc2443001f81325210c43000487d27a76d00d184c,
0x1dbdba7a7d13a5352889e4a3844c001a028843669dbdba00202779eabf1c02b7d1e5b42524e94d,
0x256aa16400d0467d0d04d159819c009493a5360589e4a7bea8234e196c3f4b581a38597f038a3459,
0x946827b466000dcd452d1bc0054a6310c4c66900d18597d067796c4d452d8c2827f1ed95b08b0821,
0xa38d91c000369ed93870002679acdc1bc007e1e5b5f60b106f680ea1985211b160ea9d3152d1b0ac,
0x7d0664c470680a24106d5c8761d126bf86c058007b74bb0874000dc3324a09870bf82bc65f10a545,
0xdd3634c59a394627e30aaa08f1640005a2f8ae5d98623759a21676366900d18671bde5afec47bd4d,
0x4034619c6700059549567585366900d19fa9606694a05aa220689ef19ebf79459000487eda819800,
0x7f5789c22d1fc004106e72178419143899e5fd533247e001d614c53001f819f6e4d5fa7cb131c000,
0x62578a38d520c005fd577f4e29c1788b48300265b3c1c0a28da387e66d9517507211577217f38902,
0x3891455c5d001895e0b420c0020d041f9c86e2d6408765e2a775c7e0019b6545d41dc84088345084,
0x3ddf262f130c5f9c585310e5e9847f1fa8d0e01ca3ad5b405d410731d98910c0066d951750772083,
0x10c006a1a27de20c2aa823c5d002528160faa220189a27be779eabf797411c19a6f36e829f760535,
0x375f39cc700007d7da70164008bd2c506279164a804593a85d121ef94843afe05d8de5aa19a88067,
0xadc7f001d8d825e148ac72b160ea87135357e9e9a6e07c18708c6248a54faddf61f8001654f52ce2,
0x1fa800c66ec585c97ac6728710aa4e51c0b1fc835fb2a81c7e001fa7a706a6e0720c001c1f389229,
0x4c6c828460a1c7e00152559d698265ad44991c1e83c1e0006a3a8583de47ad6ad62e093d151a5282,
0x12c5060588201aa1bd796bfb11db7bd9a401a87e06d8287e5dd28dd018060001b07e07b74d80ac,
0x4c1f996e0d1f80081620ab2ad274989b87e5fa9b7a47e001f995658c689297a120e64eb1a970547e,
0x5251381df1c19fa4d71c8846c1fce4ab0989bb0c3007abf8730c6971cc00aa70e0987f000fe1f934,
0x7e65b8347e001a87bd4981df1c19fac7221ab20539292a3f0e0d82ec5836001521a8581e07e6a1ef,
0xc7073001e5afec4b21db669007e34b1b473763602b25e14a6e4b40c284361fa05882ac0d8004d130,
0xc88970d80006225996d5758366f6348053d52607808736a0fe1f99a81620d8eacca498060007c600,
0x5a54745c7f0023480cfe499a87d0730019ad8ddbdb8539de7a54abf7d078795a86f5fb95a340c66e,
0x9b898ab2054c28f854a5304c5a6319c582939647a58141fc0054afc1607fc6426306941fc007c4bc,
0x9bb5205686220006a0487d1414f474a0a259946cb56c87592dbf8b697a21864c01dac67294f1fc52,
0xf177a20f791c4d23000896d5b202422530544882dac6228008260daa70909889002058820aab098,
0x961f97e88a4b1418820aa348c079827636014a5e8260d0eb09c582e060001a8583d089ad6944d5d6,
0xafec476ccc6693522ded9392dd5c36001a02884393da5060367e0736f5e5afec476d001b47f7ee56,
0x12c506058820a80448aa28d0e2930d9bad8ddbdb8539de7a5d5770c66e25e3022f220d800795e9,
0x97a058820a25ea8ab28d0e08b0ea934b7078a0ce30329b0c0a1fc00d8ddb9dd52b40780ae5e2d843,
0x81627122a868a200d8006943689665b55d610d9a1cdfa1fdba796bfb108a0d800121f44f446c20b6,
0x961f90da4f8bd2c5062792a017dc4868a20aa08fc15db669ba7e9e5b10d1341820d8000da2f4b141,
0x262718257a0c80e946c82ec32001594c2099c497c205ea0a218c228aa2fea48c001ac110c007ee56,
0xc1b1c7e843002308a12d0d8000d9a8121f49e9414f5db8bd9a93da51ce25996d5758b610e05882ac,
0xda4a4b621aa20539292a830e0b27a0982eb130a0142c002017be77b40c00ae5e5d5d81780081df1,
0x796c4b20cc4c52d2c08bd528d7f0430005e4f54981df11fddb668437e02c0b0009ded03007f00230,
0x76e779e9521e2d02626e0ae5ec84319581b0b0007e0fe10dba76f6e9ded00ae5e249f97e97e17800,
0x76c7554abfb40e17944a6f2097de94c14071780089665b55d60b1a81fa058820aab2a80d85e66b63,
0x229ba76c43001e510ec412b54160b09440d05f2603400aff05795ba1d6d012a0901e942280066b63,
0x96ea91840d0028d7f0fa548e1034437bebfc148a12aa9b56d018424c258b0d00d0020901e9422800,
0x7585397665ad4496698b078240dc0d001770d85e7e08b0360a205a8a79317bdfc386bfc1535229fa,
0x8bd2c5060589ea8881a27bebf7941ed8c53131520340066867078006942c4b14181620806a803774,
0x3944e4c77475b72b141800018dd1d69775c060005de63760dc97818000180c80d94a4f8bc0d0000d,
0x99dd83725e0c800dd1d69775c0c800682b81882c001a86885d7de20aa08fc15db668fe6e818680ea,
0x5e957df050dce222a94c260d10c005e12e428370022f4b14189e450604894a05aa02c060000ca63,
0x90e161780054c373884c001ca1c22d128009de7aafc3f938710aed6b406e1806991d3f54d8b83c33,
0x1662d8c437128001663e1e536840cf90c5900287a30ac2a2c15f87181df9c184a771f01322d9ce3e,
0x164a79d609164002e8583d2ad49a092285e2813512a9b1431b0c452b0459002077e655c184a771f0,
0x270adc7933d4719c00771f08ee4993610188005fa9b2a050b0f1b0ac52b045e002261806991d8b,
0x7e45900024ab60901c8a5e8f791c5e81df912a559630649a1fb0c76189ca53e2d2d0677cdfdc805e,
0x91d26a1d8b134174c5352e8ea2271ba505012a9b10c0013b0a166d5d2c5e9658b3dcee29d7e8365b,
0x180c7b574b09135ab442827165e8ea10c0010def6a1f7828fe6f459b13601b0ac14a51b20aa18069,
0x95a586a02482aada360931d514d4989b842128004b14181620aa0431206695a586a1f7828fea343a,
0x7ec4683656c24331180081620ab04a4f4984666e6f4522642bb0e1f499f40c6566a1fb1280012066,
0x19a566a0fe835bdc242d0cec349a1f114004f5196f559108466a1f44986c8644e114c33171611400,
0x1301f934825a881df1c38c1b42c37bd3d465bd2b21fb05260a833634460004a4c2092e2a911448,
0x1aa56a5d310743f0e442c242e7bf166a1f70a800261199b9bd148f291ec10aec387d260c42a85c2a,
0xa50bb93a51d300d0026399e6b7636397a606690010e25b574b1144681620ab02a4f55182615ab424,
0x93da50ab74758539766590a6c66900896344b1416f6058821caa2b5b02c51a86e728510dce2aea09,
0x24c2b98528d736e06000b59dd1126354a0179577afeca2c294824b2ab416001d40580d0c9a028818,
0xc8c37001051d98a6d87d0dc005ae3022e01db9e9c897c25c2a00018b59dd1124a89da58801605800,
0x7a5775597c77497b58370ae5e3a85cc58370019b654ffd11bbd084300037685981f744d09be8d4ff,
0xc8820001410584819a56961a8688319b9f77e60a8828daa03889e930a8430de42ada28058008076e,
0x6a1a27ee0a95a5888e20976609968d0c5f9aaeb5aa22bd701c0e0957976ea4ebf7a4204d7168a1f8
]

private def ch_2_2 : List Nat := [
0x8370905800814160814d062d67744498d52929e5dba0189ebfb2988694b088e20a52b52c816001f4,
0x94a4f7d1a8688184b141882277dea8c148f058008ae2397418000164e9f46a1fb95a580cdf94e209,
0x6c92c85f97e97e0dc00a5e1791cf10a8005ac9379601b5aca775525d4b0384989c6948242000016,
0xbe228111512626e0c42a958ab97a6106c28c86d67e0c00dda808000824b2ab444000989b82a2ae5e,
0xaa0204f5492626e81c310aa562ac7297a610a2d624cc0be1a806df9c4420000209a9e5dba01afd3b,
0x88205262ac034008260dc2428000204c07e4d2096a2077c70e0ccc1636d60fe610a02000220816ac,
0xa35f90e29305800035976503ed8ddb9de7a05a2f93da58966588c207d1a87ee560cc319b8284c151,
0x14539890b48328311400081051c5856c48e0dc00685984187bd11855b342859dc94020001fb82a58,
0x8240eb0694a469b20ce00f03b95a5881d9da343766d95d1342115a16f8688d6e1c760c0dc0023882,
0x128001dd051c5851180066d9516f4417d4bd0ae18304500220816acaa0166a1ef4f4982da6e9c752,
0x119a16602041868d13166c74216dbe52e358327d11800c2845119a1661061a3446c74216dbeca235,
0x8327d118001dd05615626b1b1374b117d4f1280012805ab44666d95d105fd0ae18314b4d8b111800,
0x138b177162942161280052e7d8304e00046b0406d4aadc5845129a1661061a3446c74216dbe52e35,
0xb3446c4805ab44a66d9517f44c7b4289235b85be831ca4d8b111800129a166106d11b1d085f6fa35,
0x1387741585589ac374b15cc37001a166106d11b1d08ff6f84e000972db087f0390ee5b677090b826,
0x7b5e99ea4e946c2a2e190dd30824b89c6a9380464f466122586a0437e828225f76742eb370a016ad,
0x7b64e22cd4a3531314460026a53b01939ed10c004f9469e43d759976503e8b2309861cbde6a7d5f2,
0x97a6111ad17d1f56a26f7ee561f046000b64f5511984895a092e1a808aa9834287dce10ba75c9316,
0x3d28d528c71640077ac12b0529466eb0c0b2ab08528332fb191380065d940f9de9dc4324e30370fa,
0x9d4370004e66859824280ce7a0b85e4c442c583a3168d138003d06a9f2a987c2db0c5e0013029e0a,
0x9fc59000fe83724118000dc46759d89794213cdc1984895a58681a87dc4e6f5198d1519f20947203,
0xc582495a970e468002779fc2b87ec3178000f9d67625e5084f371bd466345460947275119a87be00,
0x1aa47ab60f825512626e14ac10aec387e7c3d34b95a97b44ab1a40029d31826150a04410aad0bad5,
0x1a5de9dec17bcac945a8b0caa7dc7e52a20814be1a319200690019a179ef6a1f71fa20816ac1a0f7,
0x9043000e12c06ca506c0035fdd64e1b8001f828828806766f22dfca346c001d67625e5084f371a0,
0x110001646965d9410dde9dc938c0fab0cac1b84f7bda81fa208146c29e091120dab675b57247f256,
0x5b05b0140068598419b117c5b44c6c00220816ac1a400392094c220ab00ea46940ec5900220816ad,
0x6156c17c6b2c5dc7c15e8fa35018001b1051c5ac6c56c16c0600006b2ed30170a1146c414716b1b1,
0xd4b161b1056b1b117c5b44c050019b6545fd1113d08b1b8536830200004aaa406c5820414716b1b1,
0x7d5f27a64e9467ab0a8ba6a1981f067e5fa6a290675ef0e53d16671c38980b8801a405ab02001acb,
0xa69ef81da8c19f9018008be4f69625996230dc434f9469e43d759976503e8c22c985dd872f79a9ed,
0x82a05a3420aa0387a627a4c200025201a050800600277b582b0dc00aa2b68a020001ed7d5f27a67a,
0x652308b25d985dd2cc377bda8689f788d2c8800619a587e42093efd89c2baa2fb23c852470f01800,
0x19d6dc047976c08b1dd6819a08256199fc9493a62e0512620885a5ae227018001524e35c2000197,
0x33cf54e445002b719e2910c009fc5e8983d00245aa02c881fc68a7c7be26178200013e51a790f61c,
0x1d98bab60f18a0953dcaa502dc64291144a10e55a59f910c00891d79c23b92610128007cdfd51d9e,
0x9493a53605081ef89da8689f788e2010e7c259fc82615732753d0200022687c68b0cf71606a91c2b,
0x695ef7d1418ae6b1d1fa5284300020199fb505a888da58ad049aeff7f06d9f17289a1f1dac308000,
0x4b141881ef6a1f71162793e0a13a8d18043002a81760523c2e94f1087e7c3c0f49bb1f49045001a2,
0x5e566958b19a23504200019a4003d08256960439493a535ef6a1a27de0a88c4ea34600800010e23,
0x98142371a02882077a77b04522b25194caa9f14a89ac32fb190b8800d02d92b1b4c45028699a3227,
0xc22c23505691c97092f44c545ad44d7e6866a019069f1c5b190b83d001425397144034003747625e,
0x9bc8b7e9ed7d60393a8d5a2c2351f909022bd1a8ad4197c41ac67160b81a0007c3c0f41526e93a51,
0xa36c2c20d42d8240895526aa9384df4c64f31428c582e0880050434372303ea5e9862b696230f59d,
0x3c0f41526e93a51c22c235097091315557026a86aa4df93e0a83692c9081088006766f22ded7d64e,
0x1e090769101c0095a58069ef6a1a27ddf90881a0014253b0193b752a834000dc8c0fa97a610887c,
0x2f49a1ed946c22b0b606d4581df1c37192542e200634c4425c316a2e8fa48357a419b3b2bc9eb5,
0x7b44b855cc06c006766f7f01a0001a199fb505a88adf493da588e6801dfc674070035f1ba4e2a819,
0x4e94d7bda868a0a8801b6741a22e8d0180006cf41507cb0824ad44488e0929c1b0018b1245694623,
0x640001d42dd1d6976798b007003703725e760070000608197651de9dc34372303ea5e9841901e52,
0x4ea05069a2695ef9ea2707a457d6a80b01b002208d2a86f62706800774fd1f27ab03087bc0968863,
0x6f5ba061dd1f0fd4b2c0c201a0662002653bf449ac81db980c0566e024000aefb24485c1c1d00252,
0x3c0199b8190019a6e8fe06c001f0fd77b0802ec1064005094edd1d69e44706c66122566a1a23b234,
0x95a586a1f77e41b77a770667c52a34069bd8148f89e4ac282ec65f22f86fbf427a38d937d5508000,
0xc648009a4a4c62710a6e089fb6f1fac503a3169d09000963087e8976f1457e422002234b14119848,
0x1a26941e07800081a2694487d27a0794177a2b9aeff800245282695819064007edfc6f026001f2,
0x8141b77a777bda868a2306a209f2a889dbd078f73d18b0140029e091181e0001e06a7f7bda806c1b,
0x7bd4113c0600001008038e63cd1f4801010cfb40034050183e01da002770dd1d897a60066524e94d,
0x98df8801bc7dd4d8947f9953d88c060013e759d0af047122524e86302400dd1d8d8dde9827750a23,
0x1495362f896bc9964f54a2381c78104691f9306a2097c70e03400cf406025db751ce9e853c15f4,
0x34621b12a803e05a48190022f0614107800c2461236a906c00759d09762ca085721d56c26ae18419,
0x93c196f634909f81cf05c280d0b80d000327e305c282e034736e9f40655206c87a08368c2459293b,
0x36790263409409001d47380d0664298e34759d0af1ba122524e863034007e201c15ba7bc190001e,
0x27a674b473339bd0640001d420654113c07000487be7f8d1bd8bd2c9481a81419001a8094fe03400,
0x9de7a0fc2b0c6d08952c94a2081609aa15189c7aa5c060001e5064f896093920729d30526201a6a8,
0xe398f347d200404005cdb38ceb3bcf0066a40974b747626e9c65e9822303407751cec5c19121ef,
0xc5d3d1f8981a419001f4525f181f0b034007dc0701c0098f5c985dd0dc09001f8805bc01c0000402,
0x82816c628d0e2a2069d002152bc2d938623bc5418948801c00844635062306800535498966581e23,
0xb46c20ac13056cb02000d8dce76e779eb050240707a4f035a8065fb95a580c4339b9f90a1454e097,
0x4f9469e4af741dd2ce2c9766153a25aaa6a7d5f20214981e02c19fa7e5bc0200080c26958229b821,
0x515383105c97a8d0e80d0014d526259960788f0c4f5f16a1f9172559625eb06120e64ea5c1502400,
0xdc1d65eb44b606800801bc21a5e984b68b2d19f02695a5805dfaa51680b5f1c6419001fb961f9,
0xc1e090240d6a1f406625506239805591c1ca560f4e2077c70c02000996234f41a50b019aa4e06419,
0x8bc184b22089ea823f1026955170859780d002094e1558285c97a8d0e8090001e93c08749de9ba71,
0x7000194641ad5306c00414716156c388620680093e2f4b2fd88227076a806400749de9c7070264f,
0x1b679a13fc1a075bb374e20701b00341d0f44691a70681e00178a9dd70740055c51831ea89243,
0x414711b56c0880069db941420001956933fd041d0012426e6ec1ebd3bc2391c1ecfc1b655980681b,
0x341d0c25001a11f464ae5f04fd4b765ea941be83235c8c24001051c46d5b0230001d08341cfd98,
0x6ec2409827070e25e0648927003c00375d933e4909c00686b919026001ee799ea52c240002309023,
0x6c009a66a06f081003393b1505c130ac319ba88b33163ac0f91c14a585ab4822d1025cfc2366cff,
0xbb41491c1ecfc1b075980680f0001b684261906509153b961606c000699b3fdbb090279d2248c578,
0x26278a03855416a883c03e258466ac1df50aed103c0003df5c22c24909b9b813c1cef05696b682f,
0x9e4af741dd8b25d9854eaaa230dc210640f4b1308942882433ac2d10b40d002208160aad2a8a3609,
0x85ae503c000699b17cff5fdbb831eaa0c279922405800075980680f0004819a56961a87ddf90353e,
0xa6c0a0002bb44ad95a590a83b3825ba21f9d4a9bb6aedd841491c1ecfc0f059a1098641953f54de6,
0x2077e70606800a6e9a038bbbbc160008aa50b90380f002258466eb726a039f57ca9403f0c81c0a,
0xb300f00021b081504e6eb300c02c0095809c2021c1c0bb08090019b3fdbb7a97f7f5ee95ac20841b,
0xc643b0a6a1024009658b04814b302d0c31907800b06697d5f2c642ec280f0b41a0580b9658b04814,
0x3ac160441e024720ce4ea871904c29b2ecc030090008aa530a044110001e086c204ecb02c090b715,
0x319b3fc846ed7f0902751d57130f58927003c00414715b1f0131dc192248f80c0000f1731ac1df9,
0x3c1d083410933f662b71c6299c27390e1603c00d1025cfc0f68426190246fae5859534c90c03c00,
0x3f1a03c0007420d073f661051c56c7c2b78a6709ce43858140025962c12052cc048000c4139b8eb,
0x1902406dbeb95f08593f4c90c02c000319b06cff09dbb070e25e06489270030007d47293a69a845c,
0x973f030160482102e940381794409001f906b1a7c85c9a40c0000f02ec2b6aed04c5cc680c68426,
0x4f9469e4af741dd8b25d9854eaaa230ddef6a0197dc7e8820582ab4aa2b3826275440a0242b05344,
0x93e091f951a50111a45c9780e372ef028004b2528162782694045511725e37142bbdd003ab302800,
0xc064e741dd056b385d8dac4160780a0022f93e091f9511725eb04dcc064e0a81502c009280a8be25,
0x5553a7e41a9620518ea8740369a27c7f1f2cb0010000a02d2c94a2081609aa15189c5c97ac137142,
0x4005cdb38019a668c070200d025d277a6e9c677c1def6a1f702a23062609945591e4f1701f89609,
0x404005cdb38019a668c01689a56dd03004000040200e398f347d2004
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1233 67 0x3000000000005fe00000000000bfc000000000002d800000000000000000000000000000000240020000020000000022240200000000000202026240240601318292107390fc00000000080080002000080000000000000910990009001089c1111110000008888801311311111112828c24906e4787e0000000000000000000000000000000002000000000000008000000808000000000000000801080001802600011429c51011040000000000000000000000000200002002200222000220022020200220020002002220202063000108f0080000d45dac000000005225c40000200004444457746000000000080000238b00000000220269000000000240000598485a00803302420410400c15ffcd6ceee00000000017765246660410400415ccddd5ffe010010010489b9aaaaa02223104960820b0431c71451c70dddddddc11111111eea2d9249649e59a5b2e1259249fffffff6bfff00000000000000000000000000000000800000000000000000000000000000000100000000000104004104114410000000514114d74500530d21071474516dcccc88ecf8faf9a8da88818a000ca4042a120008c26120410aaaaaa2a8aee44444665cbad8018c59504011b95112189d0104889940128caaca08aeaa6a22bf3fe9fe7ade1fffff8f
      ((0, Nat.shiftLeft 1 132) :: (Nat.shiftLeft 1 127, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x6319766962638000058a946526318e6098c0019667582668000058a63e5194998669826319659d98,
0x241b050514509447119a000ee400c3664000058f946526618c6657c6599b59d970000162a5194998,
0x675644a8638041303dda4a8004652a2e92a00232299be8f1506740045250455184a4bd66c0030d25,
0x6692a47517494bb4a8005f59b9292a92c63804136756403dda4a80069a32674a64719d0011a1b5ab,
0xfe388c13f80045d9b95000925416c97794c003b59966400609964816259d945e5b65dced2bd99,
0x45d42711c7350225360f42c8c958004711d1b6550024591a4893a4f4aa54925743f9776d9eb0752a,
0x83cbc16c8c42d4d6e1fa7e56306dfc2300059d5a6597c5fd946bdb3791774785e892555a0526e114,
0x8b46796000030048965700114509c471c8c230005d1776d9eb07577001965f17f651af6cd770891e,
0x964003c1f75781d75a0104e59002580301368e2d049a70b152756362f87042e58001d67395e02cf0,
0x625995dd6578f016c67889ff045a30400869e3654a58001bf890239645b7fc1168c10021a78d952,
0x5fd946cde479d622311d45c522300024a584508c509c45108c0013d14975809be472556ac4b53a58,
0x651e4148d74fdaf6d97f075f69600060996481675d1775e5e53b4766f4af958003fa565dd1e4817c,
0x36599664002ed209617c650576d9e44fc5236658001745dde45f1962ed004fdb67ac1d2ec004817c,
0x9653f35ce34a9552325a001af7ad74481f65fe59002585564591a48925745dd994fdb67ac1d96000,
0x1c471d4416c8d6cd0b6014d64dbe5a25b001b69641d9640035ce34a9552308c0011d45e582d058,
0x4ed510025b508eb281a274c81974e52505a6ce3016e5b0014421a079740010c0f39608510208c25c,
0xcd544791d4ec97c00358e12fd510025e4450a544d14ad2b000791d507978004450a3295168507,
0x579939720f744590f6097c40b97e5e4ad111c22b41cd3564ca1ba1f1640041d3b780b8345846b907,
0x55de7165427120f08859000eb3eca0689d32054b2265d7e4e5061bd169fc8c229885682c9a76a422,
0x68e058280d021e88e00541c0093a4f66cd30011e480bc5f182651284923d589557925b3b4f05fdb3,
0x89bd6c1b36019d591076f91c53547538df7f4c114d0b8b48d1352241c005a04a64dda5354710c0f,
0x3b4d391a4555656790e25f196589073aca06894b205ec9757d719be5a05900092509c471e0f51027,
0x959070005941d2b35ce34a95595859000b42891d4ac009688c289070013f4511717d43288595d177,
0x5dd6438a3214c530019473c3d87c006a1ab8842d55dd375d7c66c00609205dd994fd1734e4691555,
0x579d47582d87c00509c471e0f51027089b33c580251c0535475314937dfd66d504721f5f196481d7,
0x57855751d60b4550017d87c906cc96688819761f000f1701c65354952da268d65699a980013155da,
0x68c966cc13269d487c00751d60b5d400196481626517487dec3754d5254b689a38001376964699a9,
0x7b0005f1e45d11e2f25f52da268c966cc1326cf14254c5261f7695e55e2187c007e9fb0765f001a2,
0x4fd1434d4391a45554533ae1f659201556265174471ec52d52689a8259b35409b39455001ec6f97d,
0x12dbe53a315410655e1f8e0703a90b304550009b549d37482a87c003c10630d0600144509c47b000,
0x594486a5a3049da579d57582e9600015599364ee38d774a9205557c5fdb3791e77b11a4506896175,
0x3a165699a91fc127695e755d60ba60000ee3c5c04fc98450d317543532465260f9159b509507191c,
0x91a45981995dd7f48055001439811c6f99b3a14b259a298000261505314966d9b0004868e08205c8,
0x41c0060c48706344719b7b0e85494b689db27c5900259165079685560e58275b06cd41450d3175ec,
0x68881968005085383c5d14c00452344fdaf60258001ec4513f505b266c00364ee164e37b1148d175,
0x74e63164983c453000eb9694b4fe6198c0027c2d76e62001fa7b41d98400541526a260001af7f896,
0x74d1e9245e9224556a240b86c988590024691555569e45d11e17a240b86c75507960bc50c53989a2,
0x14cd3164d93b9416c09d38d2a7b0fe5555a5dde44797517a3414c004fdaf6c9b65041d3c5eb25174,
0x19b509c483c22081b38a49455d020800034d3f6d81d7ad7447a4917a489155a8906c1b52d16400,
0x1c1278ad73145376b820000ca344c7361273b08a228001d4714050700169335511d4393b215284cd,
0x52c812c9a92453f7ea5d971f906dc6395d16005a29c3d826297e1f102d57335074448a378e94287b,
0x3508c166469163d5555a6fde47a9744785e8902e1b2551b5d5989a25a04a469d350e5b080eb3ee5a,
0x7b0a34f4c146a32838ab1650427c4e74dd20a84e0005613da71640038d2a14c004ac8c0f40014d2b,
0x13a1402e322ace81651a510647fe0100c1303dd100c001660e1322d0b08e748590000c02dce02c00,
0xf40029ca96a40b0003d364ee148a458dbd505b0791559151b91a485706c6ae4994d5e3889114c57,
0xb0f5f80f40091a48138005555a7ba249802e1b11a9894d531c78c14216e1e595a98c85605e0b,
0x6bdb26d97f5041d06c57389eb245741491e924df1784e915557b83d394f12c9a75491a5354271c03,
0x93a4f94115461292f43d001c471e0f534226cd93600200024c9345559d965f182650204751700d3f,
0x2209630168000340e76a2b01059001221823259053869d50b9d6048048ac550001303dda14c00,
0x1d4711e4ef1ec003f45e0d032390ef1ecd03c87b001df9053e9085e000538685a8200d165da0305b,
0x9d8071a375ac4d4b4a7001a903a0808e30088276c1b38c980182374884d230007d5f40748a0007b,
0x29dc7231647681202a285621a030048ac8c001c02297d2a40053660531c72300d820238c05a6c1b3,
0x4f1c46f4546c1ff240106a4dd229645323089c23091588221a034597680a164003940b2a54d9814c,
0x334001e439449e0514bd000608c854044617fca70016414c8c001444f1bd150117fc8a001a323144,
0x31d18001071e43990642619c53089c360dc4f8c562d2c53d15001513a4fa31d07000bd3f50a444c7,
0x4a800420ec3bcc54a400150112b1b08416b33569454bf3322e339181e4d8371083152700151378f2,
0x42108000742b1bd4a80049dbd1d12a758791d52949c003f50a31c771cd0875800339291e507460bf,
0x579da01e2849d7d7196c4a8cd5a5081e529339bd8b8546c0cc454590015141cbf330de8b8c71dc73,
0x535080011e481282f0cd001745dde4388ed5f196589e816413228e52a54d9814c71c8c699a929d22,
0x37dec4e142710c15f48f2a60f8810b089b05388b4b55c1304d82e390b42e7488b000597b14271ca9,
0x179050c9540016933871545085d97e6c6428614690527001c572d9255108000791c4ef1c400420eb,
0x42d93088276c1b36f54e1d12d8bc4c1355780a3729a328ac5368c1276927550751c44c001113f4d0,
0xbce43d8c5154005905b16c001c4ef8bcc5010f60bd3778127000eb37dec4e142249c43057d83e20,
0x415e06854855000340c53bc7b0021a8205e08a3081d4c041bd6e4550d15c1355e8b1da0b9cd1ee2f,
0x3311571660339bd6e45431c001551841cbf154003f45529d22579da01e2f550e93e8c7154001b937,
0x1d5bd81c101ec005a4c78202281c106f4ce3b07b1c4f68bccc1c40029c3948a4157a427698601e2f,
0x16da90405500020395c66017d6cc5b699a90480e154791c4ff1ec39905e09093e1540086a0849c22,
0xe33ad3a4fde947d2150ccd5d177165e4388ed56c5f1e0a06897c659627a0555113c6f4546c1ff,
0x3f8d716c00479209252847d212f0590013a4fde947d2150dec508cd5d177790e23b48b56c4c0804c,
0x75171579ac76548334000180886cc7001571bd0522c00284b3341331ec00390ef284b3311331c400,
0x1d0c7689a342813231a61cde0750ef57948764fe0007b3fd396848b8be2e1d0c7689a304c8c699e0,
0x3f539680fe564d0690778bd571bd0768c5e528cd00013231a9768b1015ad4ce165f9070008b8be2e,
0x30918000778bd571bd0741c0068d4a9064261908339bd3f92350a4b71061454002e850754fe000cd,
0x90508001514e58d6911504c8c699074606f53e2f8b8781d0c7688db751505792c7694841c003bcdc,
0x185c429c006d4cd5a4d541c7b460ec1bd0868e2f8b8c7334003b0d8308ec0006f8b8ce421765c642,
0x8a045237fcba18522184004e05b288b41e9214bde97964a61cc1335ec4f1bd48cba3f922230a7,
0x415a13349325e164285e200930012e7854a334005a4d5330f4729395da42904318597e62da5528ba,
0x3f92392d44711ff88860041a76a62b0ad64770ba178fd3fc7b0ac004e4935647b6918d1794a17800,
0x69da90596414e24804230ac004f1bd6fc546c15b29ce3288b41e9214bde97964a61dc81e0c9185a3,
0x53d484b05e001a38200e035a914c00131421760f130006642b3805b289214bd3d5aca77981d8381c,
0x24c001d0777591024c003145e6353e6c4614de2f8b8741ddd644061000f63a53b6f49e2b1dc18400,
0x1849724d45690b1761dd6b57b184006f6272b02642a281dc97000938bd543d8e94ecb16b5d87757b,
0x4f09d6f5b015093000e5719c01c8985ad4c885504b55e75c5304c8c6a4bd3f461415123146100159,
0x98e98a077178003b129460ce309bd3145e150ac6c1dc25c9c62db14f854000de634994f9b125c00,
0x53169885504b55e75c53231a9150795445e33897390f631403000cc2fe2f3787725c006f62e89ccc,
0x5d177790e25f19658967964ed0ad3a4fde97a9e847d2150c4c154a260c5d24ce5719c0184722616b,
0x17a15c508dc4c000b58fa3f0ac00004026298f946526618c6399700e438f6445563e9184e95859,
0x1385404c48745ce3ac436a42e119a27482d1500068dcd0b9ab7382a049a973c43150004991c2f84e,
0x69da923e365920a2e48542ddc18c2d6ad195404d8e44d000137440f674f12a549154006591b5f15c,
0x52cdf134002e56842c2018400735ce0b85e000120284a22636164003c4a92514952d47744df0480a,
0x505b2184006744a7445e03c550016259d945f1165d1773b45568c4d1645e5711918c8d1851c6f865,
0x6a6362ac3d0001320dd120c00235a226c966cc8d000819748d00013745ce03da61b15e4188c0013f,
0x6d893001c05254b74412029a98d8ab24c0066c614511750c3d234eb3a1831748368e081fdd10480a,
0x83c2209db06cd80251c013549659cf5f09b0013f925b65d01d7ac970012b3c48368c9360d174fd7a,
0x46d6f015677ccb5000e53ac436a4b229c003c49b150eb589945f1165d0a95254b7409b00142711c7,
0x82967590ed770852e80017e249544a5a1d129d42299c483c27089b38c98003c2564c558a5475720d,
0x5254b740b500142711c783c23089b389180251c05254d51dd0745cf37e05049a76a57c23d6f0b596,
0x3c60f7008368d425260852c547456f59c126a5f32ac068d8b5000b53c4ba3ac54589945f1165d0a9,
0x5dd6f458ba524e84194b68d57590488d4bd001d07454b04c126a4e8834ab0323b2e8002d52b17583,
0xbd6597c6097f6646a3a098525cf1a80052da268c9f1211c1a86b731db5706a0016259d946657c,
0x6591b5fd5a664be00167591062f400049a92ace82186b65967591061ac006097f389992447c8286b,
0x190720e0640060c9d6c1b3505147b05d1a9c16f84868e010746b1795c2f9672e5997ed771a800,
0x8c640885a6a51a7fe320485e5704b0646b6591b5f155790480016259cb9651995f177495f70d46b,
0x5f1825fd942cde479c51358de4e4b16a5a003da3528640012b3646a45d1d505b02c04815dbd68e01,
0x438be0017794d311ac00365004496f0edd11aa2e4e06e430308360c0446a001570cd061a80065936,
0x37139521a112000434e20c4308360c044c2001626517c1aced434af1103138a0c0c0bf001570c833,
0x6fd558f82b2de472c15a8fcb61a87a2883c7a5d12fa2e2fd964d97c609947917492534144c2190d8,
0x790525d51d6f89251e022fc0090e3d4f1386fe3e0acb78b83c8fdd12d8be19000122438f6444f1bd,
0x241964756712968298586e147538c23b45b2bd728b45e0a4c9001775bdf78360c0d5bd044c200194,
0x334006645b59d82658cc000644511a5053d6c0c99164794c5b6099658967650ed668c9001552fd7c,
0x741c838ce00194790525d51d6f86851d4e8c5fd80a0d8315007813045bd8d1d10d55a03cf08d557,
0x355a3835476e15d178126a4bd10cd5000135c80f6a4ce309476e15d7382e7482d688461150b35400,
0x2d84800114469414f6536c247915553357c24196475672e4d5741d104c126a60d2f547595b833400,
0x4e06e3e90c384e90e9a30c0808346a0004838cd77b0c93316f336438f53c2ddbd6fe3e0ad5a8fc6a,
0x50dea234eb3a05d60c8368dc182149019d1049a98d8ab324004f0b74e8b66fde9448790edd12fa2e,
0x7060859d495bdd17cc126a4068d8ab0f4008f5558f82b8fcc94f06a6fd5a1a8009324d4519b0f517,
0x68c302060d234004519b45d2b50c8d3ac6a0006a90e4c9351466c3d45d43234eb3a05d60c83151a3,
0x2d8eb2fa2e2356f3246b281a221a0c0c02f4303d0017c5fde7324003b48d608af6588d0011138839,
0x83009190000c02f43048000481843d1aa438f6444f0642dd3a6f5bf5563e0ae477a55a0f23f1e9d1,
0x3c10f978c91cd11659105c9a3591a911464000761d10b1a800394eb5247f1e1b96ea2f06dbd1220d,
0x4753f5d4587ac6b001936f9681a800910b74e8b691dea7a4975695b0f1d12f8644e22e8bc781a8ed,
0x6bdb26d98006dbd6f076218d1610b86b93b70948518e6218004d50e4449c60442521c2218005f517,
0x6cd3f4514250dc483c2223400589945f06b37df17bc466a568590433c0864fd1445d4250c2021800,
0x5bd7f8359651cb91a88621800249801a9478093d4514250dc483e05088276f56f828ed0d49c001af,
0x10662688857e041001174f4bf809ee51c9c0009c45d1d4fc586c9b6128a67ac1b746325d00f68df6,
0x59d5a6597c6097f38891271803506a51e024f5145094317dc471e0f816245342209c2e9546c42e0a,
0x19041394eb2191d29c4a74441000a06894b2246a744a7472556ac6674d7c1ad967bd622180023486,
0x7d1ce57d79570296e420389198b01b180228ca0803c540023d5563e0ae3f1052b4e9ea7a47a10400,
0x6c04d6591b5704e15441000e53ac54281a25899452c892057c1a9d1459801adb329d745dd1c955ab,
0x24591c974511750cb526c9313400106439152b91c974511750c5f2d45423542711c76020f08827,
0x700545254b744ba049a901a362ac540018345d3f5e9b615400701475254b835d1018126a6362ac54,
0x1fc436a5fe1185668a0007c1f001d07454b2044604dc083575031f20100a8ac600009320da37a855,
0x6a5c01186268d8580172071ed56a5f5d1e42a44300180259a27014b1800045d1d4fdaf6d81d7ac60,
0x1e42a464000230885a6a607041bd0d5097f1671180010dd074481119a904e0808c5a10c0052443,
0x6f4220d60a10c0007c606bdb34fd1450c43472606f970614645d06b5c9a38204607c0097e615686b,
0x5f14765a0359d6f7d81f00180251c052547745cf04d7c23e0d65a025bd674f4ed45143509c483c27,
0xdc3642846001821d9bd658af10c00135551501f3acdf2344345d1d4fd3d6d81d7ad745d452651c0,
0x3c41f90e3d2dd3a5563e0adea7a63f568b6425120ec797447f0cc434448368e0d11a2f4e04807c00,
0x4e5486804d0015d581ce104005bc314343c000130f07d7aa0d5bc3143438000370d8384403300041,
0x83051001964d97c65047791744d051358de4e4732c5a03bd481440059d964d89f11d0a1ccb13f0ef,
0x3f033000a20e9e90f04d146495d177790e23b57c0d5968303f0e800145626517c4c577388ed0fc35,
0x910b74e1558f82b91e3f2d838744be8ba2f0cda268d7203da98a8a60e9110e48211d717a5ad4ed39,
0x472550e19646c4e0e000589676517c5f4654586a7397751c1368e0d52c59049f38d8060e00090e3d,
0x81038000928093d451420e9245dc5b609726585e8195c18d190e8002e596608bc16d135dc3a0011d,
0x3b4432bdbd7a4060143c8e1842e153709904ec3a0024591c385a04a6d5470e9179253d5dc5b5c979,
0x5a04a299b5745475244d8356f16d82659672e43a0e8005c80f16e325bc118304d001a38354b5bc5b,
0x1a38344a6516f5885b659821280051c7d6d441144005f4651a9ce51d4b04859836367a80612800,
0xd6d0f41f3b8e00cd2b35c388f5558f82b8fc3a4751c954921460212813745ce13465650177901f,
0x8941269c300bd528d8370d8f80cc001944b79038001755f5e40cc00004026298f946526618c63997,
0x2b03d0021c84d6f08c5b3b45a2be320f400651e41483a0011d4725524a020cdbe5383873813031a3,
0x1340004d727445b03d6f8ca1b0444a001ec505b04694e8943d04d727445b1340f6a5770c2327dcea,
0x16ced10caf6f5e98c83531c311444d809fd23c1e50a1716a13078008ae2f0480574451000300bcf3,
0x3b4432bdbd7a4c71443d0024c9352b938e335e4f9513d0cd68298586e03a5f19659c3d129a38716f,
0x115a98be2b591580c83f439053d4c4134002d16838db84e0a68954e48dec129a38716f16d8265967,
0x51859001454ed393f058001786053015000076018382305a240580055d580c903439053285200037,
0x1196409503804aa5205464064000591045e4c95c18000030126a62b0dc36118ea78c7c124aa684e6,
0x69da98ad640dc36119032a9ae60454786010b42389064001d11044d48d0b3a9421483f8be2a89836,
0x798760014e48d4271d4d41158532261ac0016d775be1c8355b5b1bf7a8581816259d945f06403012,
0x40d481099e6419c5ec7d0000c049a76a6258ad64028376fcf07a8e731caf3046b70d7d4853d5d416,
0x8716f018ed7a4431040056c416fdea48c58509c471c7d6a4268c83f3e1460f99e6419c5ec4100164,
0x4fe118401b104006c9b606c76000d71d9d11062f55cf010de90161c5b04d5605241041000370d841,
0x7a9e91e87f000414e9ea7a55b10ced3c157591a98ba2f1165e0d8081e0e9378df30110620c68f076,
0x8ca2a2bd573c0860003f3e1460f99c679905ec860008155c053c21b2bdbd0d4830022e8bcc720400,
0x29bf3c0c72bd6b1adf070d7a80423168410008356d6b135bf160860da2f55d581490420c001f486,
0x3103c4cca22486d35e0a620298dc2900023092061ac00104a24847f4e8837440c049a98962b59037,
0x5bced10caf6f5e90d53a018311622f144ff015d10483b1248769dde6b97b1ae240b82d735a5558e6,
0x1162b1ac006099658967650414f0290f4a64e9e910cf055d648a829001bd8b8af55cf0104001060d,
0x6f4764fe118401b210005edb15d9736d9eb07489000a61acea20c782ca2b2180037d0b3048300037,
0x549235094d71c8d000ea0fc831e22f8ad57049d10c90540d59340795298d6dd11304f2225924ec84,
0x6f53b6489347d234fdaf0e17e4cc380014250dc47fa084f8226cdb15f893000764fe118401b23c00,
0x210371146b69da98bc0c0fd647445e388f00c80d215053d559340795183e635b74458964c8d37c8f,
0x5605241064000371146b6a62f03164744f00148586d6b1344d000d71903e0013a7a9e97a07f56c86,
0xc5d13fcfd124a132d3321000018c76f61b110840022f8ac5155c123c1d11921b040356f4510016b,
0x69da905964799035d0aa779ae5ed734c0160016f0c43c3fcfd32c3c0008155cf0210510fe0d5bc05,
0x475c4826b4470003e2887f4853d2115b5adbf1603c8343f1443611816049d11f62a55c6405800,
0x4dd103c511f55b209e901c398bc4605800160816f4050461b208006fdea1607d000476810a52851,
0x165c82905800058456a40f0f8a21fc4d8356f0c4fd3fca12cccb4cc160001303dd103c003a816,
0x134f04155b5ad586fcac0d50e8ca0c3103f3d44d0022e8bc741c0ed2100055c053c21b2b1bd0d44d,
0x3bca53109e4cc9b000a22808325c007a9e91fc0720e2f1e0860004d7a07f2a05b13400211570c805,
0x11da04294826c1600157014f086c446f4352700056dbf1f4476810a5209b55c64190008be2a1cce4,
0xfe258ad4e2c5b82887b4cc9e6894a681b74e44d00016689a37417203da9134ea218971909c8b858,
0x741d104c120283b84e018ad051fc1d0fc6f308ff134000c90341477564d01347f21a13134000160c,
0x68e138046b2887f0746f7443201505831591ec3f3d546681b74e4160003b0308b308ff1bc003a84d,
0x5fcfd4e5a06914a13400589676517c0593c7b1bd6fe2e1051f48d5b55d413c0447fc27134ac6a40f,
0x15058306e0c0f522c0068e0d2144d6fd3c1621b5ad581810e36cc4328e62180056d59870a28587b,
0x6a5ff8309c09830658e2114ac5de007dc1c070005bc313fcfd1eca7002168317f0c0e22700055c32,
0x3a8308360c0441c0001c68e0d0c02f010e23e5d15fc7b658456a5643d548685454e4f40700003c11,
0x8b9570c90540d593407b2c533279a21454a4e5b7270004e0e038d3c6f5bf2895a56d21504a78581c,
0x680974294826ca9001570c805415032c5e2515394d8c135ca2859335fca13f4a9000e038d3c6fca2,
0x1481099f1080004c0f6a5d127016658a956dbf4f058145a225c64190002a62e8bd3c31c5868847,
0x4c9606ae2457c2336e011497a1422f76c361188d70c71521a167cb30f0006a8e61c581518ae65471,
0x1505134520008155c32014f04161b135bf0d4520015b5adbf4f0580f8a20f12183460165d11795c,
0x78c3c0000a29e2b8340c270004f1ec6f5bf8b91f0600a4f62b0306f8101d1bc001493c6fe2e55c32,
0x4e43c0001227052000166597c651e40f052744121bc3e204a255cf0271bf1f43586d6f0c4ff21c49,
0x1ed961ac3f3d5466dda04e44d000ea191a30f0e038d3c6fca28b957149d10c9034154a5647b6dda0,
0xc4ff3f43b125bf2853c3803e288cb4cc3100032015058344d059962184d000e038d3c6fca213559,
0x198d2438520007b858fd5fc52001bf1f53c1340011de22c56669049001a30dc4d744128ac0c8356f,
0x2b1965f09a651b07901819000214456597c651e4125454e44d56c824f1bd061b07fc9a511d348c52,
0x8bda436957585e20f0000f08455cf00c41303da66a5d10c80541452688646f53c38058058490c400,
0x5203c3a90a145a2244974849b4f557809e2125466b0ef370e15cd6186095265b30f00027da20dd4a,
0x60716c1ff1082171e2a09042001570c903529a067cb36b0dc5cd81585b11240004c0f6a5d111da0,
0x140003a891808597445e570498bc810d8460216b18132581ab8915f08cdb8057a141db2344f70e0b,
0x745570c805140864043486d6b56102070006b0ef0d21b5ad584396a14181681a452850001a562d4a,
0x9c3100029104e04f0310001c0c567569bf6584d4f17c650e07903c68c3e289214f44227c372222f,
0x16d383241665816001825c9a3659670c538380e34f1bd288af484f03b541591a95ddf70401d7fe01,
0x6516246d5c0721c5a11d1381c0001303dce9556829a32128a40700090d558f82b0f63f0c41c1fce3,
0x8fc160001c16d825c9a3659165e6048042318d195705e734120302e8900402a2b070005dd6f4597c,
0x700005a3d90e4c9352b938e335c1c93d3d95016000169324d4ae4e38cd793e544f41c5563e0ac1e,
0x7341269da90b82c6ad5e0a9d31a4e73052658ca32922d539b815cab811061f01e00196459675dd99,
0x245ce8507c078005bd7f8582c001ec4f5230781303c8c699ce57d501b1b86649d5fdbb0780068c5e,
0x3e42f0c40068e0183423169a98c8450fcea0c4000717c609945891b5701e38c9d475630b1993886c,
0x65f7064000c41303da974632064c27dc3f0d4ea7fc451d1a2510218012388c4f8cd75794070e62f,
0x68e1c5745e049a92f5650c4002751d0e8b015dbd5f19659d992ed6f0c572804230885a6a5ff8c835,
0x3da9338c27dcc30d0452b12a689bd0d5ff0882188e000b44f73a1d57431000ea42c3f2b6320d000,
0x8705e5b01242e360dc19001a98d5574195a8d0230a21d8cd6c1c10b0d00058967650904743104d72,
0x8f5550ae3e8fc1938ccc7b13d5dd6f48c316597c608c97903a5d44b475be1a14e8c61f5403403da3,
0x5b0318b8041795c575320d00055d5841831000e3871388b95756106078009324d93a4f951416c01e,
0x831ff5102647d235d44b0c42c7249d87db80b0005b0318b9380bc480c0f9514470c4008341e2742c,
0x6dd332843c000e36e1ec4e1238b95055d060d0006597c6097f651b3790a40603404c0f045a66a5d1,
0x6c1570c8077fc903c1057a4262b15940c772c6230f1a28002d13dce7244b5e9e50f4001454a4e545,
0x2b15940cb1279300f939515333d09d6c146501b40f80011dad65576518e10f8007b13847d238b941,
0xf9a2419057a44556503770b12603c0c4000bc303a8f92a0477a139514f41040055c3201cf0415e9,
0x8a010d1ad680540f0004e5456dd3528434000135c80f045a66a5d1830310d0b00f4418b9570c807,
0x115d1178ea0c22e55c32418f0415031c8c3564b1529e90f09d195b048c1b176010f000485416c1ff,
0xd9d140c3202800049d10c90540d592c54a0d195680a10f800275b05041b47e011743d001a904810,
0x7a4340000c0106b010000c88b4146b5643f3d54629434655a028434000ea0c03f8b8727a43e8ac0a,
0x7dd646a41d042017fc27010000f1642f4f030c4402804744348b9380bc30120f93d4c8010001c834,
0x81c1e000f1424c6028003b8d94f1bd6fc76569995dd6f0b1626517c0c5a38341e0f521504042bcf0,
0x111ff06e0108c258c0310000e042070b0006097210da3658f03b5646a56f028614f1bd47c1051143,
0x3ec340016f035d10ed29414ff2016e100c56b9124edbd5ac8f034001853c6f51f511430b1a9590f0,
0x448c5104001e4754a440001380c1c6388fb6243e0016b5622f4e0303ec3c001bd23d6b5622e4e030,
0x6db05bd4c5aced89c416597c79dd32589a086280d846440cf0d800589e814c0e6a5d15903b414ff,
0x3b4fd0c035836192016e5ace94dc6e645125a841001bd8b8764e13f47d2150c5d60c9880608701c6,
0x7189348e1284c6508a170ec00529463a4410007f3c4720d84011a2f4e0415be0d0bc303e436000e2,
0xee0d5bc0e6a4ed590350343b0003c0fa2f55cf00d441681454ed114a43b5645e6dd922256e3c988,
0x5d03c4fd21251d373c963acdf4e0c18bd1155c325150568159529a40ec006d9f60743c00162651e8,
0x588447a00e6a40d5900d0017c651e479c186c09474c96268eb20c41000401183b6597c325e479ce2,
0x3b4e51044465827000f10edbd1d93f47d2150c0d836080d02309c106a6300940d0016f388ed10596,
0x4e14225a2637d570c8c1414d01e5110d0001d88f4fc106a51f4861150c5f06db016a0883d6f508e2,
0xe12384ceb71823981896f0fb1683f8c83b0017c325e479ce25d03c4fd1f4858025193719d373d4c,
0x8bd3f55d1f3c1430d4425bc0e38a2b0fc3e0020881c22108004853f6d81d7ad740f16f835fe0f943,
0x589947a03b0fa0d8696f039a9248ed808354f60a47d4317d4216a0f0ec000f8383adc61e1806bdb3,
0x38002980c4c85e5703e00162651e80e20d8096f039a94f4ed47c3550c5f50a0a16a0f038000d196,
0x388ed5d1800d43c64d3f47d43509c48802083d4e20cdf088373060a8bd570fa2b049d10c905438d0,
0xd80d56c276f43b39538039214fdb6075eb5d03c5bcc983596589940e00d00092039965f0c9791e7,
0x341303c396a5d1118078bc0e0820c5bcfd2016e1f8e96a937034000c02f3e42000010025bd03800,
0x3f56e1f80e09c6e3a4e42c5ad5153b6f4764fd3e909340bc008ba2f1d07742827001ac4494503800,
0x6adce04c7c68dcd808126a42a0553d74c4c3961a3ad652591d04400044096f4090020c8656f5aced,
0x95011184163641904400044163b8110013f6bdb26d876075eb5d1165f17f650e27d9622451b5706c,
0x8093d05e320e21a5951d8e9800e000154578e838000163b83600061058d90642a002439324d93a4f
]

private def ch_3_1 : List Nat := [
0xc07c7445e015fe50d2312df2981506a1ab37c2d15dd34749801800018058bc0500096251d30ec00,
0x808300f842471230e94337dfe15862016000180057d5064df25d4420005515dc0471500f80068c38,
0x7bcdf7c40b02407101e8830200fc843a80b00167569967a97c5fd94388910181303da66a5d18c817,
0x1783a000eb981c05d580625ef424fb0d43f8c96584dbc8482205c0004c0f699d18c95f5404264d75,
0x37dcd1940b0011d0896557da61000084c22088003c00a0280084a17088220018070260538df95c65,
0x8300b154570f9a66a1ab7011d03d6468d520b49477037116360180002c17101800e9c0109ab9802e,
0x20353c157591a98bc450c0ea020006006d6ac6a5400b000f10183c5bd7f7f99650d626512302835,
0x2167569967a97c5fce20c07c7445e015fe50d2302c4b7b8df980080003c5bd7f7f99650d2302c40,
0x1400475ee2c9a7548380020d8096f389f659c9165817000088356f389f659d965f0916503802000,
0x8c0059d5a659ea5f17f388301f1d117805051fe50d2312cdb0e1801b46a8914e549a70a1c78b424,
0x1b46a53823892571781412e2d36c3f549a73a84508c0008e135a03336d5269c450a1c73a8240c225,
0x19d2998047408001a3020e54f4170143c5bd7f7f99650d2308d1d5a0a608a320d5643c00500180,
0x18009324d93a4f9502a0d93f6bdb26d8766f41d7ad740192b0140f6a632020e53acb24751c02c05,
0x65962651e8019214fdb61d81d8c9eb5d03c5bca8830ea0fc06000a037ceb5f53864d5048d4253226,
0x56c06395388be2a1e0a637c0847d21509c471c26085b38f180018004fd3d1d8ce8f1eb5d40800034,
0x8bcea1d01a000083ad38509c471e26085b3531807001700096171af79e005f01a659e8588080007a,
0x83d420bdc80816b8ba2f4247409d0a4a473018006bdb61d9bd076327ad740f16f5fc0a831960803f,
0x5014590934034000d93a7a9e95680d689a37400f0e409699a901c063c41a4fd1f485430201760c5d,
0x6c22e04c0f0e4096a5d181d6f3b4fd5b87e034803a5aa4dc0d001a2020647210a5ac0e1b8b1391ad,
0x7a014589e46597c0400004c09746077fc075bc1b89ce23b54c105ba6596b22a5f01c001c9832743d,
0x3259406db03b4a419cd24c80d0000d3ac0768c176597c79c3b01c00588317a017000120402c179ff,
0x341303c39025a9746075bced3f4c35b87e0386e3a4806880801c0068c1069da905c8e095968057c,
0x2162e8ad57031d1124325150e01c0003c096a5ff0b1e858818659e45f00800007374e8419578ba27,
0x485e950d447b22201c7a56ceb1e0a068808042118681706db0659ff5f0c9651e479ce23b43b0c0d2,
0x6298f946526618c6399700d6d07c118f5550ae3e8fe40014064f1bd6fd5a01c1601005000614e91f,
0x1800004026298f946526618c6399700d6d07c0560816364360723d065550ae3e0123f0100000402,
0x10098a63e51949986318e65c0307c056097268d9659c041852101a4c934d30180090d3a55417,
0x3ac08000f10283501d1d1005701c006009470150981a66a1ab5902e0b5cd770650dc4537e362ac07,
0x5900969d5237c33194a67362d05407000121145e39c140fe2d0240047568088353c1646a6322c8a6,
0x9513f6bdb26d8766f41d5e5eb0f1168f56f5542b8f9fe8363f50d2301d2b0218002c6a3953d5399d,
0x79380a408000010098a63e51949986318e65c035b41f015825c9a36596259d94010069324d93a4f,
0xc001000010098a63e51949986318e65c035b41f015825c9a3659670100790e3d4e9550ae3e7a63f,
0x6318e00c1f015825c99659c040180790d3a555ea7a4430787a3c0ed55d6f83408394eb318783de2f,
0x10098a63e5194998
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 599 75 0x18000000000006d000000000005fe000000000001ec0000000000000000000000000000000011101000000000000000100000010000000010100000011000098c1400a01c87e00000000000000000000000000000000002808000000000000008880800000200000008a880800808001461000372243f0002000000000002082000000000000002000000000022004400200440004000000000004000044000401300000810c008000208000008000000000008200000000008801000010000000110000000080000000010111000318000047000104020025600000000a808a2000000000222202ab8b00000000004400051c1800000000800a080208008204240049464050040018067000820024a777737372000020000b7674667720000080002554440555000000000244455455511001000880090092c8a48200008666466ee088888881259249249211609408600400003bbbaba2aaaa8000000000000004000000000000a00020000000000000000000000000000000000000000000000200000000208004004100208020208a0892c802820828b557656454457575556440004000000000202000000020000100707555601553352110064664004064200206442402044620025046200245562553455735130f89e4bd39760bfd7f83
      ((0, Nat.shiftLeft 1 127) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xa34e76c5577018a48102615e754d542351ea3400619946b17b69dc355dc079d8a54d544811e2368d,
0x5e8a2755ad659954428e000e76c5576f5c0629204098579d54234e4478b7299cf6c84664dada3800,
0x755ad659954428f0027f9de789e4bb2ea8da3986651ac6c97b69dc355dbd701e72998a551a66c0f9,
0x2898a489b0575de6155979cee5528f00186651ac6c97b69dc355dbd701e72998a551a66c0f95e8a2,
0x6c596749d555dbd7018f2898a48902575de6155979cee552900028f36ce76c596749d555dbd7018f,
0x5515372cf945cac289d87557e658ec4415261d959392b9de789e4ba0f28d5919a2f1dba340036ce7,
0x6f5ce79de22996154d7545dcb5fa2b8b812a3800a3a8fa4186651ac6c97b69dc355dbd701e72998a,
0x2d8e33e1172add827e47a3d27a055c77a839155915d22a168e0003d1da4b8bc3207270a3c0055d63,
0x54c12731cf1cd7745e2b5f8b670a8e0028e3d11a70d5257d566f57579de2551530d1627901687a2e,
0x7a14954c12235cf74676a3ce67097aa44002d8b13e28f001d89d94c9d8004aa8e69db95d4167a1e4,
0x93d8762110a3800a3a7f9de789e4ba2ed20626916e69279d5655d1aa380054c8d5511ea48000584c,
0x71e4f2998762113a44007f8702983474142580f05464f61d8844d1d108398e6910028e701563cd51,
0x4857322a3993c3961d11a440054cf05464f61d884748c22d15a4c00055cd73e912e0af38cf05e951,
0x5d5e30d5d0790315dc15735ea7947054d16a50009fe775ba789e4ba2ee937a015a44f447e2d238b8,
0x70d5293d8762295795e8055cf87a2da44b82bd2a44d161b5d05e68e0015355116a540069db9a452a,
0xa38e76c6909fe7755dc09e18a9e5022e8bb6152079e92a3800619946b1b2a3998629c055a9455cf4,
0xa58004814913294001576f5e7299543e4e4289d5651ac6597a441ad65691001b264dad6d97ea4000,
0x3d1946b1525ea2e059e855012731cf8ad764a6775b6788be79634baa50bb48959771de9082d07275,
0xa5d98691ad5f9b45e9ac650e76c557a34006ed573d15293d8762110a5c00629a66c1bb61690a44e7,
0xa58003d1c354a4f61d8844cf55fcb37612c9fe77208769e2389e4392e8bb4768e00199a368ea59c0,
0x2ee9693d523c5547a01503dcd7fc349a80502e6fa5800641915029800187620f5474b37603920a38,
0x6157a6be8ea62460aa962e6993c55293d87621136d800550b073de8056990012c9fe775b6789e4ba,
0x1765e1d0a600047d1d232960017e5e9afa64b93c55293d8762113a3800661a46b5ba5f9576d1b6,
0x55e8e6b5b864daca64b9384f15ed527224f61d8844ca545a984a6775b6788be79634baa58bb4968e,
0xa6c005ca39a664f548f1551e80562d7fca5a680061d880e51da6400a39a56e97f64dac6d57ba3800,
0xa154614e9aa6cf154a4f61d88a6513476392304337de822c53001547a0157362d7fc347406f58542,
0xe11c10c000f83f47d46001876229944d1da5a39129cf10d7c7a15422d1e10c006b54964dac8bd8c,
0x6d9a66c29761690a39ae4b27f9dd57a016d9e2839e4ba2ec535f84393d523c5547a01503d469bc37,
0x6d80055ce770d1a14dad6e1936b17b4b27f9de789e4ba2ee94518005e84a6bdcf058127a053001c0,
0x3c4ee2c9d876d4ca5c005e9af049b673e4e548f1430ee2c8459d6970018762110a3800051d876c3c,
0xa6c005919aa5e970027f4d1936b17a6e12905974791e20d29a000bb4b0bc6a6976e0126d9cf93952,
0x5f1ac6bd93131487467629c143de4e531529c50c0e043001b804a94131cf746760524e548f13b8b2,
0x51800482924780010d8a62da66c1bb61690519bd79d54a3a9a9de789e4baa5d206248d47970a6d7a,
0xa5dc372d7a4a574788341bd63791280595d876451629b0017f5ece4a5c005595746a920018561902,
0xa7400a49bd79d5447a9c9fe81a6d254d28336a856558e7491e002772ea9c0027f4b1254d1936b1b2,
0x9e0ba9e920521892344c29dd19d8f728dd35382175a7c5005663cf6478009fd34a7800398e3868b6,
0x1d19d8149395143105308df388a429000479a56b9b15fd7b6b1af6dc167a153049cfa7593a7a77,
0x1fc50ca40c4a40015612d1a538006f4a41b14153834589e47097429000789754a21219c589154e,
0x5a9e9dde82e8bb54c12731cf4954e2927a2da8f45cd67467629000708f35f9513e24e0503d7627a,
0x120f93b8b7735634a15d565de29000761db5329f00151549069e800695ae6c57f2f17b6b1af6dd93,
0x120f9450b7735624a5720f5d96d80029292591bd79d535529b9dcbb4b0bc6a67a939b66be9770e9f,
0x4d125a0d9574a85638a4000bb4b0bc6d97b6d8006bc1273e9d9e80069dc372d645517e6a67aa7e4e,
0xa49bda6db60014e089bd91425538006558e7491e0011e668a4368e64095679d5338e7a6da779fe81,
0x9e0a40027fa05344b125a0e85478da44193631ac63dd28ea43539cf6d8475f5e769e9253800a5da7,
0x76c34591b72c0005ea1d2c0b9a5cf9391a52b157a599a2f1646a69f518006298ba39462927953a77,
0x1cd73d466b1af64cb02e4f9391132d1d85f9727fa39a64392ed9a2f10f49591636468c8302066a,
0x695572c0009dd6d9e2792e8b012c15a59e82ed53a5525459a5644477317f5de46379285edaf1a0b0,
0x9dd579e2792e8bba58b0000b09fd3464dac6c97a4a57478c35741e4580311381573de5378475ed16,
0x429b6001ae4b1572ed4693d515490a5380061d88a5946000e6708f36155193d876228e2c1ae4b27f,
0x6f197648e55200028c753968e001ab7696c29ce56f0005548e6f11252d120000b0166f76c0055d52,
0x919008d40a158da0e338ea801d96d63e658f948668bc50d411b909a39506f14000148449095428e,
0x52000544f054db66957f6d5b76197b6b1af7a01503dcd73caf871fe0d1d0581db7666a0a42a77a46,
0x8b1150e8a022cf23954a30e729c50d01c768e0d7001d99aa3e0a42a778079182b9bc238cc761d0e9,
0x12c157a15345847359cc745779d92804c5619a4435800735cf871fe5f43452042221e854d168a0d7,
0x8cc8e6f0d7001a55fdb56dd133d9865edaf2e0d6a4e997a0428fa395b8d6000bb668bc49543634d7,
0x6a69f35c4e7a185618fb10c0044cf6378482b0566bdd36198d910b87a02850c42766465302376a30,
0x6fdc6664a40019ba3443291c0558b06629e9de789e4ba5394093d87620d655e95518bb668bc59125,
0x730d5f02ec00a192aa1d795d688792896148c0da2f6352ea2923499332fcb0000fa3f88c23000,
0x9ad150012ea2923499332fcbf001872c0b0001cd73d6345a1e8b4af35c005b9738be6a634624b8d6,
0x35c15791850d8e04564f61c8c3769c4ad245f990692465802a49d5a9cc2892c0e011d848c0003403,
0x61553381460003578de96143485540001ce740344cc0027cbb7416148d23001a46b57e5e9b449800,
0x63523001464c9f0565de0d55d7c81573e1e8b4b82bd133c1875464f520005d5407416135c157920a,
0x538007c1e35d54c000d62992a7a9750c5e35200066126559482ecd6a192aa1d5f5d68848e898bcbf,
0xed758be727918d0152e9a9597782901400399c23cd1a6157a545ad655d553035741480c4f67a8a2,
0x3b1946b1b25ed234418793d4e559a66c1265e985655d553035740317a9e5294a13e1764a5425b43f,
0x7c975585e445e0a615536d14e0001503ddb03c0036cde6457391a6a0a9290019864db048c00664db,
0x5d5617920a6159248da4538005595338192002468c82a9a97353972221c2699565900044d8793c0f,
0x4c975585e435c156a400648e05819b7ca271359b001755860f8284d66c0048d2665c00538425c9f2,
0x5860f35c695f82f08a596d80053a6a8cc236bd97559a966193399a90014466d855e9c271c2977959,
0x559bc64d445e9c271d900a5de0924796d514a400398e066190581446d932565de574298a5bc00175,
0xc56d6915671c29779594c9617da2854d4e0012c9fd296356e8bd64644ec6a5739aa3308c906bd97,
0x5396448dad6d1b02e1290015666ce087160055f97c9755900061593a794e9a82a9199108cec53233,
0xd16400026261f66a4005d60c58c348a564001b46c198499ad6bcb853800741295fcde6357b6b1af,
0x398e066164581cc7393371e295f163511ec5f564001644c9f0646460a9a99cc9a3a9597795d8a624,
0x921876d1136c17e709b0001737663320c903a9b4000f644c83764886c0005ec686bc680014e55992,
0x4ca460a8684b16e8be3264d446f273268f65cdb48ce500881a7356400026261a98a1fd119bc0024f,
0x98986a6147f42c6bd9754d928a1934a4009ce6d269713a8e1565de575c60018d5918578d4c5d591,
0xdd0941c3e24a6c4fd3e17c5f0019864d2339956590004a435590db379915fd799192c4c82a5cdc6,
0x6c2503a90e54422259cd73d8e7fc1a740af5f1af9a9609809c4c9755855f83df61349b099e80366b,
0xec317843b0014e55992398e017df88a8151361c5117b17c005fd2c511735b9d98c2326d0831f482,
0x5855678d160c5537d83b001f88a815735cf13442511ad5ec685f5af559328642c0c17558e6d78d16,
0x9402f242693a88017c006345f6143b5fd2c5cd6e8c2326d250088967341a7426a0c09c6bd3265d75,
0x94022069cd17c00645d69183b3797f4b1445cdd98c05f4c89c719bc0ec005e5d09a96138563259cd,
0x398e0641606d93e001cd879634fc00565de5742f8793e0002225a1e248000c0239187d001797c01b,
0x145327b1597795357516014005fd2c511738c09017dd09a87d6bd97558929413e4c9754fc1579185,
0x8a815735cf13442511ad8c17b5f5af55a1c864231f58591a6a53026068319ce500a02e74c1e06270,
0xd52900159575de0ec005584a6b42e000125f60a07800290054c1296c964a78ba0ecdb3b13e3d9f8,
0x734b73d8ac9c051275d37a4334a4005fd7b6b1af65164059f8079cf0b8e6469850ed325d563791e9,
0x6a52e8bd8d6f000538e6559b00016d5ea7f4d5a90014e64992001296fdc3651ac0ecaa4c92e57d63,
0x58d1a559a614dad64dac8bda976800735ce7a41558431790355e5b286594718006fdcb70d946b03b,
0x7a1a9049cc73e2f0bd8d4c05e3d9db4a9425cd768ad7156e6d14c005d473791db001324b975635c6,
0x565dc778277566a0949c945bc000db3b1106f1da5643b771de4695669a9014e2e6b41664d956b1d5,
0x769da001265e956709fe0004a04dc23cd7e0e11393987768005cdb4766339408308896734ea7fc1a,
0x24079ba4e0e04a0018d5ba2f8c964511fe6bc167a008049cf769736d23394022768003d88376271,
0x4b27f645da379f45cdd9591447f9af059e8049cc73e1b129775c5c23cd325b55b8e66d0bdde9b02b,
0x1000a115ad5464e61d1343d720e639114001157e9391361c450017f2ddbf70d9914c0014d996fd30,
0x7f800055e814cf6378453b12976800665bf4c17b6b1af6458d590122d1d8a782e9d4ba708f35b632,
0x875564a4000158a6c185129da73dff5fdbf664db3b12901400379fe665bf5edaf0581e7fc003b129,
0x6be2e5ea19001c269956850005fc5373dbf29199629cb6c185769af4a57a7fc00058127a1da001b8,
0x4a9425cd768ad7156e6d9b8002920398130651b22ecd6a1a872fe88a26650018d63dd68e82398000,
0x4c196651ac6c97a6a4628d66e70d5da0e86a1cbfa22899b8001f26958d425da2b56c799b283001db,
0x1967498f4b95d2fe7fa0d6d8e6388d486021649b1ad56d538ae8600286a1cbfa22892fc009812e,
0x86d614c92a9fd5d56d6da226c020798e26e000861f239a20005cd718e66c1f287002867d14459286,
0xc5fd7f4006157a6be65a24006c1859ba6e001994c18f645d6a18008666576816731e89b8e7a197a,
0x63425779598cd325e5b69a8ff0028a7f43ea20fe0d9fd0015d0bd329a979a28009b26958d327c15b,
0x5466a91e420913e0017e9b99862990a254e648e3375565c17c731cf61d60056437a1fd3fe293d16e,
0x9a8316d95d0bd324fdb6001de965583c153569f6a1db6000e73d2605b98d87a2f8cd3e088909845f,
0x9966c0d83e3fa8d001f67b031a1c00a1d5b994005768a7353258dfd002039954c5b98d8cc9606dd0,
0x4fa6e3fd98510ff002146618a641a45593e6d985649fda35639a43ea20fe0d93e001327c2875c55b,
0x16e80d850d9025391b66156380fe0f8c73e98793c039c9715c0ee71ca231c006fd305cd8f749d6,
0x648e07b1600c5425f1cf055e60d4629a9b6001946c835359c70014e6b6896d80085198691c75593e,
0x71db27c073359b6001fd0edb66d8008526e7b00031e88996693b963289f04fa6e661b6559c780d85,
0xd5b600116829536d8007fdec6618a291b64b29e3fcba3fc00659d27558f4b8bf9fd732e9b639d94,
0x7419b7c84d89d603e0f02aca957a7066c0039d6e636606be2f87997590150b9f88a5336d9617c1f2,
0x7180058dcd73815584e482975719926159b001f00659b80d854104d7e1f20d4190018d981af8e81b,
0xd5b6001b666d32575c6392035c55b6166c4094e0fd9806544064005b98d981af8bd975915606544,
0x9fc190018a6c214615ec8666005a05994007197d73c15816605edaf7b000a5ce46be60718007e1f2,
0xe73915d5f55b5c5cf9b0ae1f2312b8004c18f751d6994197197d731cf584157c1b6064004b019,
0x7c1ea0d5d00c66e0015b5c667585f00c5ea994f4565dc778279b8005747c9b265000ae5ed946b1c6,
0xfc2d9ca75072420e03742d052343f000f98ac5e77176565423c59b66c009b8f9179dc564f166ca2,
0x66c005b9946b1b28d62f9b98a6c214865855e816769cc73de866d5b5c561995423d11a5d959771de,
0x7558f4b8bf9fcba7183f39ce40ed5b5c66566e0331d858e6386c1042203f0018a6c2148658505a05,
0x5e87c9a5631e4887a1f20d6265e11754d76731b8768c700016055292200056c799947900019659d2,
0x5a18ff0fdbf291c3659d26298f6c2144b8bf9fd855b55d31d9481416221af5e805001ac6ca35,
0x3fc006c2145e8c70018a6c04a6144a001bf4d12c591ac5ec88002860fdbf06419001962fdd263c3f,
0x56a730a24b03804760050001937888665946b1b23fca46284a7f8190017b4a935128c76612655946,
0xfcdb3b18d129946b1b227d5f8bca431cbb74175661614912664156918d70a81579185454e058127,
0x3fc002e0bb6154c76d480c41573d1679446118003820f580bb000059e6789fc197fd2c4a935664bf,
0x851a93040066126558464ae789e4ba3fd850d8e0854fe580a68b44950543524c11240076d480562d,
0xc415735e51c153458ff001ff6b92a664bf36da76e58d651ac6c9795d5d08bd773058a12449001b0,
0x651ac6c9a7635758bcc16618a49956501d05dcff64a152ee0a134157362d1c104001856a54c7913e,
0x451065a311f0399b10f0bd892344c9cdd10b6760b40004c3d76146001a569d994d0006b92a664bf,
0x8bde8769cc73d1a3cd8d54d514b8bf9fe2b9e1715de79508ba5d1e40d5787a4f80d1ea1714693987,
0x18393e66c5dd427c95e055cf0b24608e40076700ae6a104424445c0018a059b0850c76ecc161556,
0x3058555a2f5311a3cd8d0d5d0521514b8bf9fc3193e787a9e561e79181de440ba659d58d4a20cc7c,
0x9a87d0ae409c01d104002e0a93e1132cd96756700ccb80014289cb8304001044244441001b031dbb,
0x1f2054c1578b88b46077841658ec3d91316ca2109d992e390f43c0e50d0f000756350cca20e441,
0xd5d00c5ea795533c15193d87105324aa7f5b9c79e22f9e58d2e83c0f0005d57779116055cd1c041,
0x648e0855335805b104d61243f0b4000d5407c17516c00305755dcbb8320a134700562d104006154c,
0x5dc3c615e30c5f68a1530f000648e02ee0a5804d7e43c001996c5946b1b25edb90b45c661265583c,
0x125100f0006283c4c9f2055cf5f4416144953031a1e2854c5c001911a246124003821c2bc4100175,
0x2c858761879d64e1503d940f808d728cc45001d0171b03cd855443c059e47c9750f0000f24f4c987,
0x581777e60a2bdcf0545c0014c78c495d53215000628166c2143cc1e73d855b5517a153114ec46910,
0x11454615926c0e01a1f05d45c7317d1060a0540500191126464c9757a4344f970171cc99c2c1a000,
0x196d5042217b6b19406400015340b5306b97f6d5b76357b6b1af592606ea9e3d9569e2790f035,
0x6ca2f31c9f6618a4992455990118ff919b94fd923802a57c15581e849d1556a730a24b04c0476019,
0x16779fc196fca44d1990fd8a128db7f805000197fd2c4a935664bf0fd79740ec36d7765175635ac,
0xc5d09d035062305c8f851a5e3485e9a01800217298a2860ee5c8798d82d001cf769af4a4c706400,
0x4c1d9101800146349d8910200864c1280008c22930460003009a731140056c799b2380203c00033,
0xba057a28814e6958c3c3b85e061af86dda060004995154e530b4187edda11446128f85ca3307275,
0x119e60a0450b8006fca44d1996798a70db08519f614db0fd966827f749d53ad6d63d2e0ed5d06415,
0xb8006519f6c85b741927c9778284a001730b9946c85b3582e000db39db180d96754a67f5858c192,
0x9818d3b2335a09008a61170007e133151773920a67d92150007c1b6150000b84a6c603391855a4e0,
0x58d85a3592170000542e4c19d1517f5cdae170db39e0363dd67f58508d928d28d1f1639a42e0016e,
0x299328d83b1e4ee17c00651b216cd61a0004c1ae1716e9818d3b2332407d17e6a17c0036ce780dfd,
0x3480f3a64f61cb800196756359b8b8001b180ce461569380880017f5cc5f1a0db39db1659d558ca2,
0x4248931c00544ce93e6f01cc10004203cdd93d8703c005a4f92e0ec5a159771de179d30a41d7626a,
0x1b8718b0f252871000ec3d8c1348e961e4f31cce33800531e50c4ff0003e44a6f3443741cce000fe,
0x8bc5b7418d5812e2e00f766399a8297782b090ff339a065a64544c193cf4230071c0449bdf050d41,
0x5b992380412bd7b1c5306b8549818d03dd93b0f68ce395a0d208c7d3a6461e02c9b42e00194129b2,
0x4b12a650bf6c95f16dd0634ff8bc364564f61c8c17c00606144f998629a2691560b9cd73c5f2219f,
0x2bc0067d8580c710005f0fd304b2607b0886154e17c0036cec67d4e649b0381696620a055cf1057b,
0x7400f634ff8fa2f0d8fe5548e371b352c0f001ae5ec41054548293e60c41001cf104410003f98130,
0x96c504564f61c8c03c0003da2a19b03799f03c001c54e649b0558886605f380af10594128bf6c85b,
0x36c0f0000f5fd2c4a999678bf0fd797407136cec6758d53992651756b1b227e2f558ff2ec3631184,
0x4b05400198679646c19f615f4104004c0bf0b8009de789e4ba0b80f628166c19f616055fd2c6643f,
0x65991c4db6283f9fe14604190013067524150716281985015606054b17f0640068a86850de6057f,
0x1512c9fe775ce787f6792e85c9a43ea20fe0d8190003f659d27557363ca27f5de4b8ee5645400185,
0x7f5de680d2964e95605c0016824261170000654e6c156629a23808880cdb39db15a57f680dd6113e,
0x2e12e17c004c19d6352403daf5edae4b1696056e1720a0553f7c287170005cdd98cc92170f43b0ee,
0x4a99d634ec5d5249de2f8327803c709e5b9878ba57c154544a2c24f014009fd6e1a00f8bc4a6e58d,
0x84c317a60d5880f00005060410659f539926c156629a23805c651ac6c85b855d05ed603fc5f0b83f,
0x600003dbf6643f70cdb299b26500f0017f4b12a6659e0fd79740db5dd9f651756c94e398a682153,
0x5d4196e4168295384c317a60d588190016b59e08835530c613064006fd346643f70cdb67d4e3996b,
0x59f8079cc73e9d54e0a5dd327c8347b85819e45104006659e0fcdb67d946b1b2538e65ed334a977,
0xde6d6865ace7064000b80f060194b041390de5f5cc73e865dce74c85819e4503c0067d7b6bd4e,
0x1918c8836d0ea9896816c000657f5cdae5ace7385915c44a4c9615e5d01280056d669b65a2704a,
0x109f84cd777b9f20d05c0017f5cdd96ba335ac5b3d1682426208e1e24a450bd5c9aa585e5594c85b,
0x349d8764427e05f59d7557e0d0d5e403a4e0366b0dd0b4148d170007b9f20d05f0016938ced349d9,
0x5b8da6818716cf6105ae5ac5c3d0f1645698c8e320dd9109f84cc5f5dc41001681720854e7a38ced,
0x17d755de0854e130c60d7a56216c005ad68565dc179d3075d8348ed54d698204a001306744a67d8d,
0x6c9b16504a0001967d6e651ac6c8da8bd7b4cda0634ec3d92e129b90585b180d49a4700d1f206400,
0x8c48607dcf0f1da6bd6d65dc25ac4100181709a61059967819128e7651b2359790d1ee064005aca6,
0x6bd8f5e92e874601e6458c41f12800299b2650db68196749d53698f289854b9e71803b914ee1e636,
0x9de789e4ba065bf4d199679c31044a5ad4e499af67d8505a0503c00399c267d8536ce48159674816,
0x498410fcf6440a275595104009fd6d8bd8d4b83b3b19675635288793e441001af6e17a0640003e7f,
0x953290e565d47063977789e9491850d4319aa1354d6082a0f1084a001bb539a66141905a05651ac,
0x3d83b289d37552e2518d9162f0956e9585c0002e0fcdb3d910651b2289d3755874cc946564518029,
0x17196749d563ca24b8f91803b779611e645432318d55107dcd5ba4a5883472c249aa275c868000ec,
0x5b9b98bc166352e180713d8a274c1d760809a4700d1f21c400659d58d4a21f0f99a5770d1f21c400,
0x1946b1b24cc7117196749d563ca24b8f91e6355b9cb5b4e63686861c5c0011017187170004d17b,
0x79e054b8166bc600ec799150c8c55107dcf0424e1a22e2b9cb5b6398e00c10400135190f4ab76068,
0x8d144089cf5f44200163585ce170008e6380304a001991044a9fc5c36db539102659d27558563ca2,
0x170794c860000de6d4e4a198f7517140985815f464c5c4c95d0ec799150c128941d2711d9191084d,
0x1a0ec0ed3258c5c5d5ce45de954c317d8680018f749d4180f945c9454e4579c2561643369871a000,
0xd1cd914ec0898f8e8680016317175829e27a5850c54e3995338e282947900016129af5ed978b84d,
0xe03742c380020a45c0854e7165daf0524e0e03742c88000855c9c2214001a1f84cc794c9f25743b,
0x31f84cc794c9f257434736692c88544d87221719c438938146bd97039e754ce33e1932ad441a000,
0x4cc16079cf1624519d325d577828796154e9e95310800789e40d07900068a19913da3220c40761d9,
0x5edaf079cf1624519d325d5771e60a6154e9e9531a0009fe779e2792e8425b98d8bc686b9b75edaf,
0x10800105bf4c0424b068059af5ee976d45c5f5cf4c85857645104007e1331a0de81686615021a000,
0x3d22e44162565dc7784d09dd589d950d22a22000a198f7591a7ee2e8e9621341b89c68000de39e86,
0x64c68000883d15f9d0510c9d3230006463220c0c76488001327b8683d8886463220c0c764680011a,
0x89d621bd261a0004c12c6b98d5ba2f65c685d577739d04cc8c3da8663dd646a2e8e9621341b8aa0d,
0x6352c5b8881a00070d7b1a22e8204d54d171a000539a60641900068665946c91a8b933135777b834,
0x17d755dc7982185538e654d179e8a55ee28510312d9cd835621bc00059af06468666866fd303d97b,
0xc5e98356216c00104421a06f665946c9c34693317d755dc79821855395316d1729441001bf7e133,
0x94027001e6861531a0000d0299a85f001946c93316d2a7b8d60d05b001755dddb8218554ce329613,
0x87a2e2d868001327b959771de58a4209dd50955c50a26544eb61d9590d8e9617e17c680c5d00681b,
0x1c3468e73d17f16d304b1ae6356e5ce33240275d579741e45dd858215338c68049cf8acb609c00,
0x18d5ba326f06f0017974177386086356e5d5538c9e4458831000802985450da1fd879ca4e0e05b,
0x6166d398da27162639421a4e32326c1ee390d90046d0332c270015c0bdcf9697c230005f86996869,
0x6b975645321bc5b00027666866fd305fd917592c6ba7f9dd73766789e4ba16d327b86f386015c55b,
0x16c0009d4e69a9006585805da1e5cf14c5b70cf46ed754c92a7b9597797317c2700199a19bf4c12c,
0x4cca6769cf6fd30a68535b52c6b9737668a77a39914228cd8d7d19786d715dc604c95956cea9b080,
0x1a5c2630578ca6f1d03d000f81d83d8e64e61c394751143ccb0f4005c55b9b0790014e69a9006585,
0x56a5a5f1cf9d61b038b1939512251c41cd10f4004011b40ccb23400615e77d15364d06511510f57e,
0x7595d0edde914ea2588020e309a4349a89c0ac790f4e6368fd58987639535086979c8d0da391e26c,
0xee451a5711815b9b4794c06265a360f40063c968d079000543b930251d463c6900199a19306b991,
0x70a115d079000db6c563151304b1737f6459a4791f069001324aa7f9dd73766789e4ba0f4db6c55d,
0x7f5de0ae69200ee57e6b1e4e6368fd61c7b54e3979c030124e1e400615e7791f454d93452281fc31,
0x6583f749d59fd855b58f289e7a212e5743b0f0ee1e4005fc3d5e5d05dc696652c6ba7f5cdd958e6a,
0x16c0009c5b1e47c6fd305fd8d4b1ae5b9737f6339149609c00299946c87c000796fd34664db409cb,
0x43c0a001de91422249cda19912201a3a86f8ca6a4c8400282b57e6b0e24e61c3943c79001fd25a45,
0x878900be509a97906dfb02800a19912206f8c9321000a5e5d05de0854c08459141fe720e24e61c39,
0x589275724515d24654a17541b001bf4c17f6352c6ba7f9dd6e5cdd99e04a8ce792e85b1e40a248f4,
0x70d1a4cd7f1a22e8781b8bd8d2fdc7359fb5e40a0016e4a83f5d5774420854e8f3e0e3761851d9e2,
0x1d0380019939cdb409b1299960fdd27567f63ca24b83b3b86012a365b57372c1b0000a665941f1b2,
0x1fd7a7083d000e63687b16c000e057398fd1ed538dde71003640057001851d9e74515315c00368eb,
0x740570003d7f5de5e563171cd9166a9a4690ac80645d63b81f57e6b15c4a16d8579df454d9345144,
0x2e83d804e738585645d65c4e63698e15d327b95b58a6d5089c1348d38c362304a9b05b014005e577,
0x28000040268da8a2e8c10c056f5c06280f10427059af0640a06dbf4c17f4b1ae9fe775cdd99e279,
0x5ce828e53ba100a03d9939cdb6c460028004c13da15936322f03c00539023985b589997ba696b9fd,
0x4b196749d563ca2488ee0ec0a0001b4c12c4f680a100fa14da4781b0019936db11501b000574aa80,
0x18ba08e736db1a01a04b12a368eb29996679d5171be28a903b96806c00028e106d8ba08db6c680,
0x4c12ca0284a159d4f40f478da0f4006f5c00281b09d304b19da0285a100a00199678db6f83f60427,
0x5ce8863e397f5374b8609a58c639638bceb4ed936fa195d1fa839975e83357a74a0d6004a1f09c00,
0x6f5ea55c316e5e3058270000a09e82a012c664e76c557028000f59909ce736db1885020fd96749d5,
0x65441001bb6e416701c580a4f78c0b5c98c620314b52f441ea57195754a18d4f81e15a9b00b0007c,
0x2280b67d9e7cc0b0011a02d59771de104160653f570154c5e25880b0020293e49631880a1d54bd10,
0x7391e581be38d7802800679816f8430028261a804b12a665946c9795d5db7422f6352218a6a09cf4,
0x3e26c5680b0014e809eb059601a0e302c000280b0f5946ca2f634bf3597910d374ed8c538e636962,
0x9cf44689f2280b5b5a66f9c505a2e87868055bd79de258931571de560eb654ad7564a8c4a10187b,
0x679be5b584538da38da0580db83d7502c0002ce76c50255dbd5b4a66c9be64c0b00186651756c9db,
0x4c55e1ca6b9a82b10c0009d304b19da0285a103d0019e10d2f0b99d09c00a0a804b12a665797400b,
0x3d5581c931134004c12c6b93da01735b9d9a1285478da3ac385b5931d9b2709a63d4a5859fd77958,
0x1d9d8048ab8ac54001735b9d96c50239cdb5b4767f5de659d2699be63d936c92e4dd591891e4326a,
0x8450988690007c7a8317a563588526e64d0585076df1454611515a9cc5d97414011d81a0003b61f,
0x585476d60569f1294619aa732145d9b0788f069760049751500c0d1426f9341f1bc0003a5d95515,
0x7a416151627c55a18673150003b55a1d22e878ad8c47b1e26c1d000059db454697625d01074001b9
]

private def ch_4_1 : List Nat := [
0x1a0317a8a538e0f58054001e9835621a0005b5c26995c779581a06f57c741d8a1175d87a8ab0c62e,
0x440ec6518d5d5ac6c89f151be4bd6d639d67ce3a2402391db94555f0280047995749d54b454538e6,
0x184859a811001d275a3a65823248ec27c909340b0017f0280b0f443666211352a0fc2e5e457740db,
0x4dc3b639d23b1960f4006340b63d8e3b12d4bc9f0ed5c655321cd5f58dcd9a41516e310464a45604,
0xed5d779314315810c00665c372d6d538e6369026507c6b1b26f5570f41114dcd589634ec110012e,
0x639864b52f3855c77995755580a0a13b55a5c2679cd61271280440070dcb2ddcd5b563538e64a162,
0x284ed5697099e735849c4a043000116fe82a012c4944362cb9645c0759c59181955d6d720e636a02,
0x136095ca6a17c7289054001705826d7bd720d5f113400398da8098e6192d4bce1571de655d556028,
0x160135315684d0015426273268ea565de1518c8be3364d727de094cc4d150004b52f571936c933,
0x64e280c5e37bd74134004a09c150e13c5866355977a2f8cd935c9f74cc4d45a28570314c5e35d054,
0x9a84d0018b2e591701d6716460655763dc810c54135b28c1935c9f7134004cc2a5844d385866362f,
0x1644e135c372d572ddbd735634a03b575de430ec63dd28e98d4098c4b52f5619564db28fc3418572,
0x4c93b0ed743b1967498f4dd8c8bd9464d97839ad7e8357417e2ddcf5d81282454001bfa0a804b125,
0x1505c58c73735ce14c5f64e2f63137a158da10dba003f14c00499ad6b17e651f186d7604a0917c00,
0x651bd8bd576343d0f40064db28bca66f58c55d37a158da10dba003f1500053a90064a66f55729016,
0x839e67dc3174178044000fd2ea203b575de9a55858d315d15e58a0e0ce740c5760b45f000da4087c,
0xf4544bd8c8bd9436d96749d56398f3ac5fa09576f680298a24883b575de3b9585505c4c52a5d04e,
0x4a1b0f400a09576f5c0a001b298a24884ea403b599f75acee4c6985520706c000444d665c372c53,
0x674eb06ca40612e17e8857419499ad0597e0f4b773c125f20906c000f6095c17c9b21b56c3d0003c,
0x6c0055cb76f5c07343462d6336d286818f59a3f699721866a134006659e70cdb6f92f659a07556d,
0xa01c54959175a4610c0a0019f06dbfa0a804b1251659d4b52f64db2135c3720e12e533584194a166,
0x3691e639d64ae3a6457e165c338d2a5e5757417683c110000a4d01106d4e3996b70d996fdc8a098b,
0x6391006c0010d7f4a92c15d990fce14418d479be0441b044006fdc3664430012c4d5946b17a06c00,
0x440b06dbf4b17f028006643f36c1b0018d06d2c6643f6507c6c91002d8e02c005fc596fe3a6643f,
0x4b52f368eb599936b05a0642108e758e81c0364702c008993d8887202c0002a7fa0682a102ea159d,
0x19d6812d4bcda599936c9a60643408e3f5c8619a811001bf5f5cf162457b0157c9b67e00b675a0,
0x4090c72d6d1358c8ea2f08c1a6bd97841585d13102c004b52f56193655b20643408e3f5c8619a84d,
0x9554914f925011000de391b563dd2751d6644e7171280ed5d7780ba09576f68191458735cf5f411,
0x440f63b18e751d615a3a08daf5ecaa4d03b4a05157e70094009818f621af749d490d7b4d1576f5e7,
0x731cf8129d2d960569f95d528564646de75184669cc4d0002570d7b6be604418e75a3a08c2500011,
0x27411001ac6bd9348ce68095c769cf12c589144b001c33d11a5edac6bd9348e608095c778f6059da,
0x5ca3323e50088957361d068309a811000254b52f134113d8ec12d7b2b0aa4d1570ed2858d5f78a70,
0xa75604edf95d42c000300b0289cc250028261a810459162dd6919c58098f5b62f64d2f638eb44d7e,
0x6fd3d5edac6bd2364ce636995479d54b42c88591918300a02573e73a755a0440005a22079cc73cb6,
0x1ec2c000160781e001912d02c096460581e0940073e9d9d55a0ae730a24c07e311ec789b02c00011,
0x1e26c15000715820b1287c1596de3b0d47b134e35c8619a8530015a5c26c134005d5f959d628ee69,
0x12e9d70d5a0b0544a23b56425001bfa117ba04253b053079cfa755a152318ecad5642c4a01e0007b,
0x754f6079af5ed346fd6b619c38098b02c0007a8261a81809da73d8b058ec810b6094ac2aa7507800,
0x294a12891907800679a036d94619f3044004b12502d8d0459d67d2d4be85538e63695c779a0655d2,
0x651ac2b0aa5ed3410c3b4a15f9c09d145d31a0330780004502651866b1b27cd7b655d54d1c355dbd,
0x8b8152da22060006551e75685289bda1015a0622215d91847f3b55a5c26d094000782e0fc1b3d8ec,
0x84d8e759608ea0f08d7e8b8230013410c1872c3b58dcd4e55c77a69560254bd8e751d68e89408e45,
0x54230002e0fc1b634f63b1946c8185d4680d5d00c5ea094a54bc2367418000e383d60094006f92f,
0x538e63681e4a81804502651866c9f3655d508d754d1c3171576f4f928811000687ac35589cd791e2,
0x1bb061c339cf4651866b1528bd266359575522565dc1045e769cc3e57706000172913918606000,
0x56d57575bd7018e4cc164b52f48e3508e075d9ed0d1f1185729a823000a51520908c0067da03781e,
0x651ac8bd265b51ea0685a101800282a056d061284a823651866b2915edc306000378e439d9674954,
0x6b22f441bba458d620f4489525664e93e42051da07275070000fc1b4419f08c00079bb0602e06d8d,
0x9576679316b4c0060005f9726b5232962f81d8c5c12d9b4610b0008257689a270d4250019467d86,
0x39d545a56b55e070700069a900641808e82a056d070e46d4e755157171bd701284a9330595b0b209,
0xb1b264dbe5d20e0ce74580317d4410013358207095746f8a5284f50b0008420e0d4250019f391b5,
0x738a94aa2e5817776a2b07000561dc77828572514689712c00391b539d54575de55c5c6f5584c55e,
0x2d823000eb08e82a041c44196749d563d2210594619ac12d314b55e6322f5b43872dc27166b5ed62,
0x14644144005ddcc785da551b9104003b4a16f423769b98b93f2d8158251755023001cc73d778ad17,
0x8434c7e4605a0010b3c8d315c000502195456002731142b9327508414954530005d1d9d89a014,
0x63e3d8f8089b05114c28930567605a15ccc394df21cc537056000572048746057000573952030857,
0x59da73de87901f0d5e90d1ea0845e4898f15a3d8f8082166c020001145393076760140864408400,
0x3dc7514c002d49e504570002114cdf3bca830949158000e96f999367254d14c00330cf37c21001b9,
0x145cc73de87925d580ad07c35051d8915e99d4099b05614ccc33d6a318e2904d929c530005315ce2,
0x5ed95479d27552a4b575571de5610c08d5a152318d4413e4085655248a5214e2e4fcad02000059da,
0x12ddc3d85e020003cd0c5707b77a6913559588ed4d0a15edea4a8237bc350c5d008c0072dc26f9c5,
0xc6324dc104005b57aa052ba111ea14230028261a819dc085b62f6318d4b52f489957563508d58,
0x7a1cf0e8573885a001454d93a2f456000850fa6a515361c8bd4e841000cc08441084009b26d21453,
0x1066958856a500d769e8791cf0e85a15cc33dc4100069760049740d454031406b9be4d07c0d001da,
0x10450215d98fa6a0255f1ca5d15915a51e80e8df3bcc2084009a40d589e81583aa50df3bcc214000,
0x55bd284ed568541040005851888ed2955a034548c40d0022e05851888ed184a56f55a1523114c21,
0xa06770844173c500585176a2203469760a56f47b214098fa5d57d15020006e53f140002b4b68c622,
0x12d0c02000651ac6c8080b83f8858d3d8ec8bc2372dc26f97b6551e749d54a92da1575571dea1158,
0x34005b477764e35c80d00137a140b0000b664110601c07808378e46d4e7659d27545c639284b43b,
0x3cceb4798e749d46f93d6599936cf6651ac49962735ce580ed0362f6301d760e31fd785ca699a82f,
0x65221378e46d4e712860060005e1728e66a045746300f8422f650160014e3985b589cd9a42f04400,
0x589ce4798e749604f59638d9936cf65c9d91dc160001688818538e638d6273976058006300f8bd99,
0x6f9ca5791e3698c64e2f5b838391b510a6b5c55b575de9ca710ac801fc534640d000165b54e398da,
0xc411001780466a044006301803e2f6500f0016d5b9ca06000391b51085c058004c93b03416709a6,
0x6352e0462238c4a16c184c5625d9ce044005704d060005ca3916c114c55c135de84d594d1751a20b,
0x4798e749d46f93d65999650f63b2210456e1ddd87653470d7258dcd0ee22054204e6455700b0022f,
0xd1bd0457c04a090200073e7504c651564404400a159d03c004d0435ac0d0000b0341603d4e398da,
0x4bc3b575de3b1a0368eb5b59f390161804a8e5f25c9f73d4250d5744c566065ad498c018c3d35211,
0x6bd7e3d4822cdd8028000040268da8a2e8c0140a0227fa0282a100b03d304b99909d9e70d34291be,
0x98d3159d748383302d72a62333c08f02c003d482766680305e7dcee09435741690b43102c006b526,
0x8c9b136ce70296b02e8255dbda01224943b659d5288ee5a55481c0b001300b92e09d967543b598a4,
0x4c40b002820468049419001b139d665ad313829804c00651867cc11001224ba80a080f0018c5b59f,
0x661be4bd907598e6899d02e7fa042ea080b0000b538dd03c130653009d946c934036154cd6638160,
0xa2e8c01408661be4bd907598e02e7fa052ba7a825f81b375946b17a034000040268da8a2e8c01408,
0x27b97e7c52d9c6a8210003e1f87a97d805b0fa078003f91f424c2070006316d8bc130000168da8,
0x37ce532023000a6288f608400881ed1c01e001348f57583070880070781c341800843637ce532007,
0xf87e9ee7c9f4919f8e808d453e8c201c006019c595ab08c00070d0600230da5c9514a671aa07000,
0x4cd314ed5a9b49b0a5de1364c5602b090e92080757d614566b92c1e085c35ed7535e0c0ca700801c,
0x70363f0fa0e88b9ca4e00c030027b5153a9f0bd07000a6131570187787f560e906000382155c298,
0xed394a15c779639a5581fce9070005ed2a5d4035e162741e90c4030013182d5c779775621f3a47f,
0x930930b67b9527d08e7e00c000d839364dc3282d00012918452642700178589d07a431084004d043,
0x1c1884c1c5ec034a9805d4214c60b571de5dd5887e2b3a4821fcd009db957d15938108dc069b026,
0x9a5585893b0196e5ed758ca0b635774ba1f8ad0609d596e4060013410d63018000b83f634ec8bc04,
0x55bd200714510e658608c407001751b4434508001c002087f019315e1627366a9a42f01800571de,
0x3e4070001884c063b4075715877806001314e57858821741cd9a8310bc2a18a6991a4c07c077ca12,
0x1c45c00c0070d0a5b97b5d5778ca2d8318d054344b8d6564f9829b904a75075d39105e04000200a6,
0x49813375f35f97276403018e085570a61334c53b5681e9b42a0a5de9184d5602b024e92081029807,
0x390e917c07000dd38298024006316d8ca39209723d4070001658c5c9a4ee219d920006001946b1b2,
0xd5d00f176824030014e374095c978a61627366a3f4608c63607c2a930100018c5b4078c86002882,
0xdb136ce706d8f659d54b83b574064ec106316d5d00776632839720ce680a05e918ee032227de88,
0x701280315b7de675d9ed7c434018000040268da8a2e8c01408661be4bd907598e02c0d9de784f599,
0x9f816000841e911054003c9c1528120018034cd53c9c152810001346c5b56657f4b00700157171bd,
0x9c66c0d1cd07e3104015058e53c80e938894f13a1a80600014039af03800100879ed3c4867c9f4be,
0x1715456d2a79c065c9d98cc82089cf3a57d23e63018003d482761d9031f7824a60b1700182589d31,
0x1570edc03b18b040005f4474d1e755c0c0000755dbd7018b36d8f6200f4943b5759675645288ee,
0x51135fcb77353458c104a0060017276633208e923e50161cd73c52069289a8104d17b6bdda1f414,
0xd1e95d13126673568268a015001f1791740540070ce76512c4957f63d1305000019946192c4958f,
0x6658b4b1259198f44d7f13934721f74cc2a0558638561551288255b5da734c499050007a15405435,
0x18b769af70d7b06c0091a4826d524c4f15d160551e37d4310580039d994958f164de054003d414,
0x4e32028060517e5c9d98cc823a48f94022255cd73e2d069d09a815651864945906e460582a6dc06,
0x86a005617d3a62809c0a00001009a36a28ba3005021986f92f641d66380b036779e003a0a806316d,
0x569759b5280c02977a4c192750806612244028009182a9a9780d5317ad754a049848348a418571de,
0x5d66d4a02f7795904c004d007650194b18f5fd7b6bcf66dc0a62dda731cf3d21a5c176061317ae29,
0x8a014001780266a589cd0a82f9a6301fc953a65023c090018b06dcc73dc33d17b869705d9317ad5a,
0x6658f49416001944b013918094c49b0555a05200550130026d9cd70264e03a55c779580540056826,
0x68da8a2e8c01408661be4bd907598e02c0d00e82a0006538dd5f97276416619f3028130280039cfb,
0x382005724c16095735cf8c1da11daf0d1bda5d574d00c000094c49b0555a098147f00c0240000402,
0x4d157041ed4a16304c005fd7b5d5af3da1c4a1da2c867778649d4130026a5e1310317056a6d03000,
0x264662cec03013380109315c0bdcd4c56202400161cd73c52769af4a17b0413404000a60187ac13,
0x1009a36a28ba3005021986f92f641d66380b03403a0a800194e3757e5c9d902986044194b18f,
0x4c000454a0de064e0a01b0be89412000f23bca00440050d3c2f04446c100018034ccd049df6840c,
0x48005e1627366a9a41f0ac241fe31928e95615e9ac0c04c1250d3c041af0dc4c3c80c0007a1f90d,
0x2267b4ea7c9f46c9fa0653c11001ac6bc1204d434f04c0480029ca3280f704c00394f22253c4e86a,
0x4c00600d03616a75c120001160012685df6a9e053c11000e53c9c12254f95c12000120401104ce5,
0x8c133298310940c4c5583a47f24e690d26a0924a0441204c6e505474e8bc030004f1432f11b47089,
0x538dd5f9727640a024073ed576f5c063d8862c0f4943b575de659d5914a23b954171e74a8e07d495,
0x923004000505474e8bc044000040268da8a2e8c01408661be4bd907598e02c0d9de7800e82a0006,
0x7b49b560e9208110406e424fe1a9b20924a31e7b9f27d13e7e8c94f5b1c404000040136be1c92846,
0x5f9727640a024073ed576f58f6200f4943b575de659d5288ee5505c56de74a80c5c2980626d4c623,
0x40d09f27d08e7e044000040268da8a2e8c01408661be4bd907598e02c0d9de7800e82a0006538dd,
0x1408661be4bd907598e02c0d9dc03a0a800194e375727640a024073ed8f03d5d7780ca6131560e9,
0x55dbd63c0f4943b575de659d52880ca6131560e904180340119eddd4219a048000040268da8a2e8c,
0x40000040268da8a2e8c01408661be4bd907598e02c0d9de7800e82a0006538dd5c9d90280901cfb,
0x6f5c063d8b03d250ed5d77996754a23b95479c0ca6131560e904180340119ec12225506ad9a68501,
0x1009a36a28ba3005021986f92f641d66380b036779e003a0a800194e375727640a024073ed57,
0x754a23b9541715b79d2a03170a60189b53188ded0ad580c8e9208109380403a329d67005d7d98c01,
0x661be4bd907598e02c0d00e82a0006538dd5c9d90280901cfb55dbd7018f6218b03d250ed5d77996,
0x40268da8a2e8c01408
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 768 82 0x18000000000006d000000000000fe00000000000bec0000000000000000000000000000000004000000000000000000000000000000000000000000000000098c1000a01807c00000000000000000000000000000200000440000000000c44000200e0000044400400000020800060c1461200310203f0000000000000000000000000000000000000000000142000000440000000000000000040000400000001300008214c28804124004004100105100104104100300001303100333003311033b32100330020033003333321031800084780000000800c600000000200282000000000000080218300000000000400010c181000048330bac8044000100c0c00eb4c40100400180cd024820824a7676667660208008009666666677024820824266666676700000000000011011111110110249009049249248200020666666ec08880888904904905924924864804964924bb3bb33bbbbb800000000000000000000000000000000000000000000000000000000000000000010000000000020020000000492c10090430400010c1202082222002083676666006717161004000100000040606044000006070106000100111401377727607261705041244600606056406040660041004400416174602171333131f83e4fd3d7e17ffffc3
      ((Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0xa4db8c167e78e17635d9262a288000c0b0385c008822282a10875ed854000040284c04856177b804,
0x79ded87a2414e2e0e8179b67e78e220020a8421d609e77b5f387a0080e50892020e6294e81736254,
0x7a21b6d5bd9665c816b10c21d60ae68005d0852eaaa028880088a0586e217a039a226930a220021d,
0x84a22c0e200021b885e80e528a226930b150021d7b5f3892930e62905f03001b8c16175de224a138,
0xd83a994178bab40621e075e8a814977f170026d14e1e9d5e87b549c5c0061999743160021588205,
0x1d87948f1a000b42d6e4c64008a6b40e41da8318001277298570a5cc59b8c16175df04741bd4e317,
0x8bf1a001394a9023fdac8bf1b0031ac6c8e4fc4a691a31db1a00141531fa129ac9171b0019766883,
0x52c96262d7bcddc9c28b309e85d29417f1805e67c66b5aec53076a7a831a7bd07c6dad2393c408ff,
0x47ded79579bf18577e56c59b8c16175ddc07431a485dcb6032971bc6f552c680070a5c6f1bd4ad38,
0xc7c004e92b77ea3074a9aff1e001bc6f552c7400755d0615ca7967d9f817c7000c5e0a60a0394202,
0x11447499367e9ac22e3d925583e126001ef429094da2f6b1090031d615c79f67e05f1d0025997030,
0x8a62e0e40e9c6490001799e7e9c5dcb5ae2b5cb4ad5094999766b0020f015bd586be013e24092400,
0x57d3022f1600185c5ad6001b8c16175df04bf1c0766fda8b1cc7898952562795ac7f1d7298570a49,
0xaab502ad7c810a4152d4d89a11700c060c6bd0e9290e00126669941a3161e5983e1d47de4fc8000,
0x438007cdf67431c74d7b9dafc481289a9d97c4c2bf4fea8aeb5d2f92625495857930378a415acc30,
0x9d4819a8008ea43b59ee72a93a40179240080e5080a49619c0b59c7729e1795354e9c443a90a4c17,
0x8ba900e621061ca615c2972b4c61bc0392e9aa058224b490226fdeaa9ed05e48f924006099b1829e,
0x5f081c8400c09f1c80009b41487a7579eb3002210e6889a4c2a2000925c88e23b8fdeb79a9305e29,
0x9688e832d7c0491c01362910500254b4472c90000c829b9323000572baf9c8800b59c88e26b7aeb3,
0xc58da1f9ae31674414001e5983e1d47dcfa94598000485615f238a4b5d6424725001ef415074a930,
0x8b8399c818417180cb23932d8c880aa89050000ea8aa8c8a4c9343780af9c8f24417256699857d5d,
0x414179c4f0644861e9254f9603d9050017d5d5913a591000861e87d4f98e0017a639783c0f000229,
0xc2f217463a90d867b9eb7ce38729c074244481355ff1cc55d371200816eb9d97bbf0c20d9d9bf574,
0x9c2c078e490ea7105e29c8c2793a740026d14e1e9d5e792400a6a9b0e59800249755244f5f64a320,
0x7ae3870244c7315c5e0560a009d1ca615c2971bc6f52e4e20294249aa81e9d00059b1d971983086d,
0x2388ee3f72e3e91db8b026b795ca9fa2405e290e6c0001dc7aad0875ca6fd85b00008ea435ddee,
0x766009d6a280f1d001c7a29240d9e19a317002a0092b40c9c3b4d7116f16001c79c1240d9e19a2eb,
0x9c41803b17615c2972b41831d771bfb9dbd4c8c49324e2b0c14e92f80a50206039d6c00028a49036,
0x9f8179f4007223e905bb72e298e66c3231677e24c5f1d002c07223e905bb72e298ba393231677e24,
0x26b28001ac6bd2dc9c004999a65068c98004c13c22f25001c471552c88000de4c15c5858b210027d,
0xc03018332792a117510a001368bdacca400c97267bd0aca30194b006e5368bdacca000833278be40,
0x7660015e4ca887c2625495ae80a830ad6e9ca10a49b26651be1c1ab3e1f793c7c001ef42b2926845,
0xc4b1139c003c97a5e071bb20648925374f2000f22187d58cf20005831a4c4280080e508091f4e95a,
0x1f127599d98029f4296215e4c3c97d5d4e75e071c4aecc470e6720d4892537457000e639d9c62f0e,
0x91de66e0577b5e5875859adbf772d015c009f5f8771eab421d701bf5c585c8ae5b67218a4179c667,
0x41f1b37400204384e2e57147c002759b4141c400c1617c2f04bf17cc32fdb031d8e23b8fdcb8663e,
0x3c9ef41cdd4f1ad3fd028bce70014c6b295a5cf120e4a48e043c80076c42238dd6699769cf139c00,
0x1dc6fed05e00076600c7aa226163001c2971bc6f5314e098c64c2aeeb509022052a0a9c399a4e7,
0x83a4a969ac62c00ca57a846526bd7a001be6e5955e8004f1303fd026b22f3fc00b41ddba5d039ce7,
0xdd5e8f8750fa944dd001ab69c4d5e80041cdd3e17a62cdd002d039ddd5f0e7001c05e97a00102,
0x776e9bcdbd3740039dc0ba5f166cc23758b7bd073fcdd0014c505aca56971d98b000dd7bdf75e8dd,
0x5cb4a4df64a06d3fae839c007b61d5eddf959635e26b4867f70a5c78b186f128482884c496376e3,
0x6f870805af850dd0001703a2e41c0079dea87a6b1cc14ad4ff001d958ea2b88947766b5f00a8bab5,
0x70907a4e71c81f6740398a57cba5284827c424c23f8f2ba0b4ad40a49ad0c019a65f013c48365558,
0x79dea8783a9ac149b4e700203942023751f4ea003fe1d5ed78bf5d958ce7952569aea2a7f1f6f135,
0x376fc5e5ea7b4ff490dd000e77b61d5ed7877e6b1c43aa801d07a50afe022a52e39c004161587624,
0xc41725d5893b4e7001c88e23b8fdcb865e67ac5791cdd795f2a4c178a6900e5ca890dd0018539e03,
0x5604522c9d4d8eb0019a6904d3c800c0b0b5ef045f30c79e1ec1ccac34148cb0fad5f21cd96c2b09,
0xad6bb028ac2ae4cbd11d2f8ac001bd4c92f1aa4e3ad6ac955f3f08b275363ac005e8f23c5123ad84,
0xbf1d9a8a9f2625495ad1c7c30b489c5f0c832a29a24d6875d72b1bd539c4b69093acac00180658b4,
0x5e2e9b018879e78757b709d9b4aa225a5641cac0026f9c5e62162c39c0078de19a0b90da70a28e7,
0xa8a003fc004d5216f25c801d90c9c3a8ed36005b3c80070a5cb49bc2592b3ac0047d3a800ac614e7,
0x6586f6f6a0538242a6bf58c003acf2498007406f66d0900180b9cab25d2cb29f966cca475e222280,
0x2ac974b1c5b50ff026a8220894754041088001e58fed378d638e9861d563001cb7463966c3297126,
0xb4c752d4008fa4158d85b59cb8e4eb49a6c771bfb60b50ca5caeed20b1bc0900b4aea026109602e7,
0x4c46f0006f6f6a04c94e090a925f0baff0c80c25c369ec3cafc41725d5893b46f0023a61ad679644,
0x9d4810940080e5080888220003c9c2972d26f0964c4a9001e5745e3b4d9b0ca5cb486f658f26f096,
0x5eddf958b53763e905cb8e63b3706f614a9771bfb6032972d26f0884b9378089294101a919b0969e,
0x3c8008663e7b8dd8e8b5002398f1cb7aa3a491ee79e1e38232050189f8880021ea35e71bc007b61d,
0x521ea79e7404008762479e1e328c88a41739e7e05232a49f23fc0080e502b2022b0005f22c66f20,
0x8758539c178ba6c061d770a6aad0ac001243fd01745d739e6c05cff0028f404ca20717acd0100292,
0x9324e3052f3806da3603942bb8081b47d3ac920076498a8888000dc8e8dd72e3b918f22b0ff7a9e3,
0x8c9e7878183c8007a9e35eed0770e7000b52b239221cb8757b8e986b59ca7b9c3972778b1bd96cc4,
0x9f8b9002d6785ca39d35710f23f8f5a083a2e68ab94362e400a4d5a3ca4e304bfa24f2000c431a77,
0x4f4f28786f79cfd87599728ff000d58c8140627e3c80080e508091f4e8b9875ea79e1e3563205018,
0x39de38e0e700185b5999874ef3fc007a8e7876d639c008e63c7ae2c96cb93fdea39e1db58b900124,
0x96cd73d6e64802cb906a938c12fe8942400876240ea68c0c398a62c96c17a4d183d689a08c240400,
0xc830b185913c2b41e8179c4864953e580f65e80079e1e49a9375ce84258358c00060178b926001f3,
0x971bd405635ee7676436a7e68729357117a3092fa08bf938bebe65b0de297d817a4d010022c66d83,
0xe9639a16300271a28178a4bf938c45e8000e839a0a8930963002388f10186643c0d0e41501001c3,
0x785017acf287a198b1e770e5c875bd96cb958e9305e29ad0c493824306aa56a022e40075cf54817a,
0xe778585664ec39c009a0398a66905cc2a4e827d8f596ce7001823763a61a44700ff39d244f600,
0x186b405e93c830b644f0218f61ea690e6d29a1e15e6857649630e549329f080e7001254f9603d8f6,
0x4a0ff7223a91243c54e70023b8fe883fc0039dcb7223b39c008e986911c39703a6f4e78b1837ae38,
0x885e739e398f0f2721cb8fe1991f1539c008ea447ac3a3ca279d68d728f2000e78650589d26a4df6,
0x3fe0585527b59ca3fc008843a0e66944cc2a4d999b81889e8d728ff0021991deb3c8004913d8161b,
0x7e22c5800040605884398a66905e937e1138b1600021549ed672901002398f1ea3c9cb8ea447ae2c,
0x816219a43939c002e60a39cff581c88e23b7a9cb865057e227a4d262e40061a445823b78d85664ec,
0xb94c2319c5995501b869b9069002210e46e9a4c2551bdba6ea26cff001ed795855e5dc5e2d085467,
0x94250020a39e128c1d5728db615796fdc2972d06f1dd4b97c8224e1f2751c5263fe05a04770d528,
0x938c38a47c05e721c4007b5e55e66b77c710ea21a82050741e4727fafe089383506ae539c008ad82,
0x9d6933325474180c230785f04ba4963fc000960a1a4e784a30728db6166b70a5c1c5bc0e92e4c608,
0x8224b93a023fdbf756d064e937770805f07ad3040888fa8471001244f66b8161b884c38a4140e817,
0x7b8dc86505002128c2d6728ff001c88e23b8fdcb865eb798712e62b82a128c2317298570a5c6f12e,
0x58c002e62b82a128c0ff8eed690dc770dd74913d8d2938161b7a0178a520ad0c3938613058358000,
0x4f872064b8be4b8002128c2d675cdb212218d2057ad1ca2e0892de88092064cd3c22a1c1e1724b04,
0x49a9faa5eb7c5f6c2c610e86e9f191480f0ad2859a2e42180b024f931ebd4ba6903c651eae6af125,
0x64008ee4370e5cb49bd2e21258ed671cb8001e57b585666d65e4ec85627765df95a2c60e0586e21,
0xc2deb7db158e061644f0481c3971bd066bc195354b8f90640007ee6080720c64caed8e18af9a0819,
0x70105911600960a2e1013fe0586e21795ed0e839615995e6759a46e3b1d977ee4b622c60e9f771dd,
0x8865cb4a052c1214c49619400799e58b1855e485885df95aa08145b8552175ca964c31000718e986,
0xc4008551c485d78224b8097f64f0870a5cc1e17b49bcc113177e5625871001855e5df95ad31b832,
0x1b832886d28151c49e0824aa5194000c4651c605786219a0369a4c88b1835f28685ddac1e9fc2200,
0xc29961b8006157970ad226c65b4c71001ed0c5e36157977ddc196d8b4dbf79a158b205884850c400,
0x529e1ba218151c8224b8097f64f0870b0785ed2c109b196d30c400329835f21778307b4f08c246e,
0x8925a9fb4a007097f1b800c09e095ad325832b4865000258283184a308c5d736e347987171e8f,
0xc369ec3ccc9506ec13071c5c2971bc4b94e8224b6f602603081b8005fd8ac2b09c41725d5893b471,
0x70a5c05ed26f2b44ba0892e0208993a870824b02c1f041b800a3d244f41487a0588465c2d7cc30ca,
0x2e000c097c2a5248161b885e7321799a5e10da682c0007a9e35e4a9002128c23175e341b9c76166f,
0x8224b9be02498b8a7a752046e0020576621a7e002e0c88a66905c369be68784f9001835f217c2307,
0x92e4e8d185808b0771c26fe5c64dbcc230785ee76f532550c61b8001b8b03e6154911c49dd771dea,
0x90431000198fa413723a919cb8ec311ba2b608ac064008286e79a2c21621816154911c49dd771e08,
0x8f0f27adbb70e298ba5cad2660e5bd9c65b0621e12d201b9742acad93485000c13124e1b800220b9,
0x99b180e5bd186249c574c700e0621e12d20524c11ba4b939d9802020dea2be6034b9bc7118503800,
0x506f80c98a880e00241375b88e9779108503a197af158e2209d31a43a00038006edc38a62e972b4,
0x72dbb8a62e8e977414567ba3c70e5c9c6b46f4c80e63f96d749bcad931e3164374913d9fb2476600,
0x6f1915508014e1e9d44b20a944a4780c4008fe6f78c7f4927e1bc140c4008ad820c70585f04038b5,
0x1640072dbb8a62e8e9773c0567b9c3971bd96c310e621816154911c49e7b7aa08939ca75cc461574,
0x8a62e8e97784a307b9c3971ca75e37ad1bd6165b6f0a54ba0892e4e808c430ec25d0ad0c4008f8f2,
0x4a1386f4a1ba6bd0580b9507f00149a05e21e0000c5058e9cb8663e79a3f720310023c165cb6ec31,
0x81453879497a07f0023a5f1c88e23f9ac7c6fdd5b408fa84d108a75ad12604e671e205884399a4c2,
0x1eb8e1c891274856222000084a308c5ca615c2971bc4ba0892e4e1fdeb8e1c85de44741bdc5538,
0x19c008647f2023a7223f19e15491275e1ca614670020576621a7c398a6009a4175fe7e77067b4067,
0x6144b879bc14d540c40019dcb6ee298e97791039885c3816b48552447127185d58224e5d0c331162,
0x19c00c1617c2f040c6416e0678f05972dbb8a62e8e977912660e62170e5c815bd8552449dd572949,
0x5e70cc1d3d7870da0b0f3d554a3c716f01489c5c002005fcec665937845ca085c001c02fe4eb906a,
0x3fdc39720586e216f5e7172412e40e001ee1d62c96cc832a694be3219e420d85ca7dd9c0b0bc10a9,
0x4bde58fc6778e8f0506f89dca0c400906447ac848b185664ec0c40003a0a0c4198f05972e3a61901,
0x31c398c2d377c5c000198f05972e3a619013fdc397205885ed6f4317b8758b25b3211732a6966692,
0x70c75972b46f65b1722181615471278224b939ca75e0230cc4615746f0642b554a80a577ec21c400,
0x722388fe1991c6939e6b84a3072869000718e9cb8663e79a3f72071001057ba3c165cb6ee298b977,
0x70a5c6f5bc4e0539d43a0da6505e29c62b430c9b08931b5ea123c80001cb72238865eb1fc008e9cb,
0x92e4e6160230dbc54154318a55d2c22b43100219c55eb8e23c8162047127c6a0892e4e728db8c585,
0x82831c1617c1071905b81a47f5de44700806edc38a62e97318ad039885bd77e0584a30471ca75e08,
0x1c5bd0e938924710003270ad8599dc926700d8800025cc61bd05d38996490d871001bb70f181a400,
0x1c5cb1fe3e1c4005dc711d4b5b4c691c400906446e1c07958574069867157ae388f31a8010e2025c,
0x92e025fc6cad2d208892a84250022b6085709400038318ad82095edc16178757b77c718e85703800,
0x1e1616493b29615c00471278209292ea1088310023a5f1c88fa416ee29322210960a8151c49e08,
0x1803aa167d78c71002eb6f1851b000828318161b8844b0e9209a06e3064e15e128c1d731cc358857,
0x1b1df795eda81858743a742969d4531b0001c6eb1b1854b9d080a4b550c114e1e4804b1b00087624,
0x8087147d3a76600a8e9fa889841e549c42335e4c0eaed9a0350380077de57b6566166c874eb1c400,
0x8e63b0670585f0409505905b87217790e4470e5c6ee298bab4b49bd998241857415e2b6086c80e50,
0xa5825001b86ee2e999ff7ee15491c77554912e1e06053a583a0da65064000040283e13c4f140100e,
0x1b022a84c14ecd725e541c40092e4d304239513b25c6c0030bc330dc3f105c975624ed15c0030836,
0xe8840026699c172080075dba096666dd3d25a5435cd696e767ac800011c49c926ea29ad06160c57,
0x210807ed271c70275d8d20000209b72168575c80c098d200000e836a288500183186b46e817a1672,
0x891e70ea6878685460518a6b41858315f021b1d908aa6248935688000080c5de30e9249a1e120000,
0x79e1e0ea6e1d119ad603189736805776484588d725e54210003625425c984eea824c84000808561d,
0x7f5b7afa676d0a054488001fb764826dd35575b46dabe28dfd02558aa6a87789d944880021587624,
0x7fe2e05c846e8885cd7b80e50ad60247dfb79e1e208746de6e21480002fcbf6ff384452211f48543,
0xadd2d4a9bc40cde6b9a85aa486fa09870ac002329e9e228400416417224391019619c3972d26f480,
0x5a9ab134b5000c642a4cb80ae0c254ad4980a2a8b9c082c00079e1ea98d895008102e7b8d580a08b,
0x3f90a6d84d6f209b81a8871b22e4002c132715d3b6cac2d4b828d5f575002e4005608b40d2d2e000,
0x766d20c9c3b4d802e62c5f1e02e40032a8a2e5e027ea802040b8d582e08d7788b4c94d97a614b52a,
0x74d3237400346a8a8489950c109f1fb39bc3700002040b8cb85a48d1b932344008b17c780c700088,
0x574c16d8a35616940d1b945d877aa93ac0039c9c02656aa48939c00b483270ed37809f370e7000fe,
0xb04c9c5b6cec262a8101582e08b5a9694b52a6d84d3064eaacc52c000952e80c0ec00009116a1,
0x2e633374b031e56b4c9822432aa2d2024b0000caa28e73aed20c9c3b4d802c089950ec0c10ab80b0,
0x9852d4a9b6135e787a0936254871ae370008ccdc37000220eb8ccb90023f991c88fa41919cb6eca1,
0x93a35314ac002543b03042ad139c0002040b8cb82e00027cdc766a802040b8d582e08d7788b5a8b5,
0x8c9c832a463768a2e6d270d8016ea0370e726089aa008100b8b8d582d5697788b2b12d4aa336b8c1,
0xaf8137f4b02b241721b88ee7c72e1978a630ea8a9c8c21f24e4e0bf74d5a2b00079a1972dbb8ee2c,
0x3ac004b52a314dd000390de4c93a65160bf4ecdc001c06f6df2e400600572c0007ec826dd3d4d5b4,
0x44a4b6bf25a86026742d6cab8274002f858930ec000eb938bf44a654b4c93ac00374f86b72587cc5,
0x3e1126b64e4c21f3149d0012d3764e324bf994dd002e9ba8323ac00778ebaa0982765446e11054f8,
0x72d52661c56d6e52e58037233a1c885e1dc7aad0b8c050f551141b96ada4445483b1624ec9daa4dd,
0x448c95b4f2000dd6ea15841d93b40049e30764dd001c88ee3f72de6864c500241721d58e23b8fd49,
0x5a1d6299153f2ae3c8003b537aa5b4242c93e4000e4ca8c92f7fc673b6a923c8e6b53da269757cfd,
0x80a50ac8ae1992f3c800bf6ff384f2a8224191ba15cf97febe8c9b430935995d5770118cede0f551,
0x7ee658552449cc272a37688255e0f9001c01d5c3972e4b62d36f469c625b1aa4c93a083cb025ccb0,
0x382678c81840400856127ee673f4e0062323fc0087a2779cfd001865df026ec5638e298ba66321ff,
0x15f0225efd772ff8cec73846e6f14bb2dfd068213cac9b503d5454a4a8fc3c8003fdba49e301bdfb,
0x454fcab90e000f97007570e5cb62d36f469c625b4060a7fe32308ca1b68aa8224ad5d51901d6ea03,
0xaa6beb05fd1001a08569b51084a9396b05429a9d15c00b1dbc52ecb7f41a086c9b503d54568758a6,
0x308ca1b504b92d8b4dbd996a0ad65b15464076031a97b87457bf5babfe773846e439dc48535765b4,
0x7ee6585527739ca0963f1a718689c245c00619011d5c3c62d344800829ff8b9bb61a327007570e5c,
0x22440aa00d0001101ede19000959177fe2e6ee3232aa0190b0c0afc3c85715c00449bb15a29998c8,
0x70e5c308ca1b6e46f665ad65b036031a872932545cefc2bafd124b0bfc9938448192be7f51f4e958,
0x6f5fb96d1c1a8721ba4c951fd4bcadb24d530a1e2c00f99497b78073c800829ff8b9bb61a3270075,
0x309ce8dd17465773e70277c0d001c36f65c4640096d2f1b91700186406297007570e5c99ab4322e4,
0x1bdba3e400855276e857001c872e3b158003163a415ee8e63c86457034f26ec568a666321fb99615,
0x8e63c6edcb61a3a4650146e41354f984a306e91b0023245e2915dfb20a67060f984a306e91b000fd,
0x2c302494d71c654b5ed222899c6039aa26523c49a287100239c603906e65c906425d25001fb20a66,
0x495c309ec34a400ad2d22b49c2c12500241158c28e986911c3465c0ad25b3106e9324e482c92b608,
0x6117e39560000ea3b9cf606ab871af5340010dcc82ce49613e00029938c109ec34c0003106e9324e,
0x76cea002fcbf992bfcdb1812471d727320b392555e0006998c61ce55c800ab6c4779630013e53595,
0x581087810001145ad672f4bd00115458f14d945a11b17eaef450007320b392146b6ab450ea982f7,
0x64973181140024b93a022ac22b2aa1249926297336dbc30d246fee73a810950435856b53cf705800,
0x3c553a11846c5630018143d7a58ec4749db4d10f0008e6b6018f57a00208306ca042540180caa092,
0x808ab08affb2aa1bf4109519262973580db6f0c3491bfb9d636556b6b868a3a2a76c160010f45516,
0x1058e9cb2063b05aa0092b470c32602d316c160012996d196025f4c25cad2d2271784524b93816,
0x6cad6d00fc90b0c0afc53897266fdb7aff0143d386a85a15323d0842dfeb5f2595dbf6f9c668416,
0x1de680da6549a9e7a9ed4901600071034c805a3972dca8e986908e044a1e70d19ad25b3106e932c9,
0x70b08ad06045000c0afcbf444bfce1388435ad120001645e3751d19619cb15a398ee41414c888646,
0x5155328163001196d6bd294109511210d71c5914110e15adcd435457ea57869de58000c119262b06,
0xb497139d60003026498200132296bd6d137539b7999fb5e8e1c09714517f00163435675a0a05e800,
0xbd04fb48429d4b52dde1436da8c09b57d0077b292dc0049d60209b74915c36d8238444958b526ce2,
0x521e570b7387026484f9513e13c002dd1238a542d44f2dc005c7162dd92451e78c0b700044950e7,
0xaf57f00302bf04f70d19b49322725625d6000215849fb3f482050b70017f6d5c5af4a5581fb209b7,
0x5fd19582ff616fdc09925c5e74523045000bf2fe614005804fbf1716491479e30580004c94e295b4,
0x385194c97f295b7af6666d17a13c00c0b0464b0636d2471d7670ab41830862160001fb209b70521e,
0x994491a40070ed20e469994491a40072c56206398ee419a0c841621918772dd1449d60bf2fdbfc4f,
0x6e2667ec4b49d1c52520304d392ea180869c0b0462306c2069000921a57785f06c219e70ad20e718,
0x1b76e2415fd196d4d05debd295129589c236de34000c098d61c00a35278c1e74500041641910c2,
0xbf6ff384d0999fb12d7aaf4a504254449774653296deb1a4006d5b45e97a001326d6bd4481095189,
0x9896226d702808aa0d0002128921d7b4690004f8e85387869856123f44f000698e63c451ca61efc,
0x8da9879c369d58e000ca5d0ad9305c4f4c38da9879c369d45c0005c77e3617000c62d362c00a293d,
0x72ab44c98b6f05c886056386d3124c9381bc90d026c8cb8c0a022a717000a28d00dacc9d5e734000,
0x290077934ca4f7bc98e000db26c8c9d6db2d8d0002398f1cb0481487a3a90977451ee70d191d65c,
0x4b85c4163a9197c72c810481432262c59935a98e77cd08c05c000a428d5664c0043556100a3a9d5f,
0x9045c3896a1088d7f593170005fdb5af4a544a56b888d234001704f5fd7c465058e57772c5c001fd,
0x32ccc716e155c008e9777b9c3466b445d325d0ad2ae4d650008f9b820a3c1658e001bb8a6666e1b7,
0x571b533254af444330007f5574b9935a8e2651cb8e662416465f014878c81b8c18864ea793257035,
0x55ccc3896a5b4a417000331058e5cb5dd944652f330008ea465f1cb0521e3222198a9e1dd1d1b932,
0x43000040a29504410d6b7350c515fe9621a95dec288006d5b4550cc001fb639bb17229999b86de41,
0x51cccaf4a2999b74910c8e5cb8e9ee8dddf9584410d5b2916d38977651194bd540010536e46a7814,
0x6d5b45e97f5a1630f03d11ea82488fb8d7f001b75fd1955ce22356a1088d001775f1cb8e50555c00,
0x49a7555c00035ee5f1540023e9055413c8d9997f5f15714e1e4644b4c97a296bd2340038989296bd,
0x14e1e12d7aaf4a504254110435adcd43545129fa960530023a91d7c7223b8fcc2205ca0e478994db,
0x3161955ce2774a5af5b544853000a5434a5001b45e9635a03c11c3daa2e3249120001044a5443400,
0x6fded8cc3999428ad603c219e170007fc5c49d1c15e297f48d6e26614d47330a2af453000538e856,
0x171eb12e388f21b879c871c13140df6a673a99a4100764fc3c0023a91dc87163b8fc17142d02e5ab,
0xbf1bd9671fac6b7952e60a85e5d0bcae84410c06556a61005c0030285efc7743cbf706bfce13896c,
0x8e23b8fc17b94b95c4dc8cdea79579bf1df3ac09116a950c3b170007ac4b8e23c86dc871c1363577,
0x1784b0017b641ed37c5587a3312e3a721c58ee3fb94b93717112c00bf0e1178001723a91d7c721c5,
0x3ac09116a950c3b170006ee198f98e4a1386e1fb6d61515ebe6ea0a7f52147c3c5504bbf2fdbfc5c,
0x1fd1711f170008e23c720179126e0d83a9948d0023a5f056721c58ee3f2c247b94b905cdc8cddf,
0x6dd54235eb8e97c159c88ee3f2c13891dc505ee52e4dc8cddcb645caf9b40f551114eb77d1f2745c,
0x6d2beae9fd05654110435555b28ccc002156e9b7484a500154234827ae478e856288007ee156e921,
0x6de8a9d8df170008e97c159c82863f4e24798c3a1f2212f0e16e8cc4340084224875ed384006dd35,
0x554f855c007ade887ae637cd84f512002fcbf6ff1785c9e8a2435ee7ade88e21e722449b83a0d8e1,
0x10283a4040800751f7844038aa095fc005e9cc82d3e392555e80055c4363da6630f15e8005ad5b,
0xa44b32cc004099573cee44226ac165c9cc060502001026b9acc952a3e1020017f40a79445f58a902,
0x2f18a4eeba6f0739665c2fc15950b40ca89a2aea2ed7abfd85409576b8b35fd5da5e951f8b300195,
0x7acb3001ba6dd356d2bead85d44a3a158c5720a18e23b8fd3891e63049c50e87c8864eb94b9b50ec,
0x7223b8fdba7b4554e233714dcb945c000a57ee7a2ce10385e7878735d9e198c3a8fe64720178f23a,
0x9b9ee7ade88e21b91205794852cc008285c5ed7364203940b0ad6022cd54234a27adfb8ea1547c56,
0x5672238165667ac51649020023a6366e7b9eb7a23886e4478e05214bb001ba6dd668c0568e98d,
0x288008ea6e7b9eb7a23886e440da050e8e16e9b78c0859d9ed2ec002ce1240a3a634bb7b9e5910b3,
0x208179ca051f0bc384cc6e8b30005c15dfb9e8a22cefcbf6ff178bb720a18e23f98deb0ea2143605,
0x720a18fe630ea21814e16e9668c1f62ec008e8bb7b9eb234bb00056315c8286388fd38166630ea21,
0x1ba6de30a26767b68a2003940800158c5722388fe19164179f1e298c810ea722f0008ca7a2ec56,
0x8724f6b9120004c0fadd4340004ea61000955958b5ee3458fa0cae4b60309508bc95346b9b98a0fa,
0x84869877200e9ed146634dde1436be7f4133eaa66a56f1000920de455ad7379c30c96cb91b90c254,
0x87439146891a4007b9eb8e23c9108205e7c7a21b87a051d2b5189832c302bf0c2775dabf6ff17902,
0x88669a7cca08254910970e6d255c00848fd380d53663c9524425ed7b49dc1a605886690e55400069,
0x46cc21b65bad4c6930ae2c302551ba4de30375b4af965950d7364f92ec0026497aa2d7021650021b,
0x8791248075b90729509925ea7b5c085500033654229654480015dfb2ecbc8e986701128662c70d19,
0x70c3260e43b60c223289a28395fc008662c70d1930a5ba246e5523c414d7951205948a5e80035412,
0x5bc8379253871ae60400295b77ed356d2be5e9ee7addd8f01704e7c769e887aa61d009ad6d7b8c62,
0x5bc8367e1caadaf0b8003e1ae8961c444f8003254a8f83e00031a4e605f04212a94e5881d89001a9,
0x2215277db4aa6be0246600032b92d80c1df47c887f6e3afab96d03d0b9516e4506253b19a4b3e1a9,
0x8f315208177ed21755c7511da7a21e1d2b580c6260cc2994398cc660c82e952e40c02e0025cb5dbd,
0xa26339ddea3e00019a5b334d987888001eb775da7a23cb5cd74ec9334ea619800866437b9eb77638,
0x279493e00095256221203e1eb7763cb5c82114937ed434843b756a85249e220008b25b3086e35e3c,
0x569bc126c7a801d56800a26337718d001eb7763cb5c82114977ed434ed210ecd324dd5a9aa8aa5e8,
0x4d68a6d049156beb06a010021b7990421ae5645429a9d150004a9396b05429a9d64000755dc23d4b,
0x4665c1500d7ba2c15000220f88b25b3086d318972664cad6d7b48ae80d8d0e46e9952005c8aaa15a,
0x6ed198b25b1b4b031a4cad4ae15400c0afcbf6ff17854911ee8b00d6dd7a4d6be6d0540017f0b9c3,
0xeea8026be6d0a054514001b71095d3e0004646d96eb531a4c2b88800105382398791472dff8b977
]

private def ch_5_1 : List Nat := [
0xf8108456e56ab490039d3c48dae90223810f8000578c2857855a001ff222e73e2677ed2150c94,
0xaa2a72242f572b531a4c2b82f000325e88c77ef2b8e3371409b3ea16f0c109ece5fc00b4ea016d7a,
0x2815164800295b72b135411b4af9fd048f8b9d7f972d20242faa57a21c2cbcad47157f0008c27ae2,
0x8cd94501fd4c2b997c26938c6658001b8c193a5f0a5940004550c3b64abe7f40947ea82789e001b4,
0xad4afa809eb4ae36591f7f6beae5b40f426939513185097c298cdea691a33c4791d94265800411df,
0x659dc8cd98b484527914a80282beb545000651977f51f5010466000b0d3009e4e97cc665c00b9c28,
0x74d5c162e132c00629767457f000a54851f995c70a1766f3194ad2b002fdbfc5e5fe6599dfb485c7,
0x80e50ad6025fc73878cb4852b970a96623332c007ede720a336dd356f0cb9665cc7e5e0a4b4931c5,
0x72c818e63b32a219a07732e2e7fd278c28578455001bb05cb056a0a7fce1220cbbf11432c005ed73,
0xb9c2fa817a090af0cabfb48aa026f2aa4870bc000bc8c026e30bc0049e30a15e132c001563a5f246,
0xab0701c000575be1c0b14da266b0b1001955f984394a3000435555b28c87002fcbf6ff178ac410f8,
0x6998c3c42f001cc82ce495470000704f8a373cee442266b9acab1361ac6b0008728cb1704b21ad5b,
0x5fe036f259972b5adb1f9502a2d0738785d4e9e7412335710ab85c52d834bd6eeae86b616ff1c18f,
0x1c0008f98e2f06b001bb159cb8e6414141332a219182f0bc004646d4cab531a4c2b85d0002f5ed73,
0x4a138288f31c0006ec5672e398c8a19041779a641cc00206631ac5672e3990417208ca385b40bebe,
0x90af0cabfb48aa25d32288006ed8e284001ce3e639282cc87003025cd7780e50808701ce198f98e,
0x2046b2f26372e3990417208ca41621385b42b2be7f42f2889c232db714344c8cc3182f00256a817a,
0x6623377ddc7a91fb8dfdaf9b40f551141a468cf11e47650870001214d5fb1c2fcbf6ff178a161887,
0xb9c28ae42693835b80298cdea691a33c4791d9421e4002508faa09400302bf0a2bf49c782ffb485e,
0xb803400143648aa000325e89e1e6e3b6ddc714344caee3180f87acd350fea70340003d0155114094,
0xaa43b0d0000c97a77e333064e0d429b80ae002be6d0aa116d20c8345e91f411df502333064e0d429,
0x1732a60394233ad60247d2b9665c4102993940304af002fdbfc347f51f411402bad22784502543,
0x9e115432a83bafaa9024700008132a219a0e11ddb771e6599dfb1c055798afbf2fd0d2ff17834,
0x47dfdaf8aa141a468cf11d946520c91d800886652b91f7f6be1e5b41e400b8edb771c58cd321b89e,
0x5fca980e506fe33ad602320c19392b973230d000bf2fdbfc5e1c2d20cad37809e1e4c88ce8777dea,
0xe6e5995c5309381d8006ed86159cb8e63b90417416460d2321cde67ee15295c7a01e247476c0973,
0x511e227b22b94dc8cde547dfdaf89d6d076002731e44a1414327800691a36acf11e400139ea8ccdc,
0xad602995a20cd1f0e5bf8ced877c2f000c5722388ee3f7ac5905c768757bbf1b7756fd99eff7ec5e,
0xd2198f8768e97761a43c0a177b9eb8e23c7758ec18e36e24405dfbc204b8554480e50309c77a21e,
0x8f9fbbfdb87761548544178e276870b8c34af9fd47c3c5488caa441101690d0006d03f548340002f,
0x61a43c0afc7ae38638e3bf5fba6aff85521178e271daa5b1a91f83c001805c702bf1bb638e3bf619,
0x776fdb42ff178414843f0f0007ec87284bc10400854a57569a0e672997060a308ad6030fc008e977,
0x71c1720987bf272bf6ff17870b4ad70e5dc8cc3f002198f83c315c88e23b8fdeb1657cc0a17bf017,
0x30987bf2fdbfc5e1c2d2b5c396343f00232220542c09d0023c2341730a651f8008b1ee7ae388f244,
0x1f8006dc9d20a3c7ac7e0021549d216ddd5829ff8b9bb619c37003f03644275eb8e23c2347e71c82,
0x204c003025ccb080ce8ad46d8c85c170001fa10874e17a9ed8e23c78d05910840ead79b9dc3ed87,
0x2167637c8400210875e7879ed4f4d89505c76498aa04c7acd58c84c0023cb99052084c91084afad7,
0x56c150015d590a4150002ec7e4d44c275ee7ae388f24405e7c7a21e2126e1506d2c2b51884c00036,
0x1e87d3d9332e95e488f41f4005f5753a4633996e1f800bf2fdbfc5e15045b5c42022bd0565411043,
0x4bcd32fe4ea8415c0b0b5ed735d8b03c1ed79e1b878e8710614f4802faf91f47eaec330aae41f400,
0x6d1bc1f5eb46c14878f979d7bbf2fd3b415bfea81785402845b5c15002388f017414829f244408c2,
0x82430b2c30c3c061c36bb18c7a218f61f4005f5753a4635b9f4b162d6c063000330aae40cc00,
0x52388f08041644424693092f34cbf92e4ea84331f6d702493c2cb0c30f01870daec631e8863d815,
0x1f33be5b5d8f535e547713ab5d0d7f40baf4630023c3e5eb0511b0cc00054fd874e1061ed99d3d,
0x8c0150cc17414829f1b73f61d2de387b5e318d87bf2fd772ffb5c5e115647f8a414a45bdd346c415,
0xb9ae12ddc405400a16750e4149a6e63082c4bc6718c006dcb78e1e3a14399a42544c4c0004c7fd37,
0x8161b885378c0bb0cde705d0520a449f03a7a25b35c4c18de1796684f4399a4c24bc672fe4e0b07b,
0xc0833886a0815dfa28c24bd1734cbf776a1b5c93130000e8399a0cb0cc006ed8670d197025c0560a,
0x8a62e999ff6e230619c3465c0ad0634144c911b70ce2138605054008f06f050630010518424910b0,
0xaec69001b77e0fd2de38061c878e3a61905912729f03a0cde886e968147418a9a185c3aec4c00015,
0xe8337a1f686e1e816891a52fa58d37953d1e9dd76ad7a98931e800c2d913c07a218f61e8001d062,
0x72186911c01ea43c56051f4339c81749a1e9e1e81e8008a69a05df69f07d0006170d19ad0179ca7c,
0x6ad3db95f01ee4c9382095208112bd04d9357c7e7f214869ae08000abeb06b8c98707e001057ae38,
0x1ea3a5f302bf056722388fdf1bf4dd050b787aff6d1e7179a5152058869f0e8338a6756e45079722,
0xbf4dd6dde7bfc5e1504c38c53130008b0c7959e67c6a9b4cb50c900b489125539130006e1838b04c,
0x75c538b0c7959e6196d35703225ed21500049d378c1fb208208fa414163a5f246c0afc72c142de1e,
0x7c4659fd24471e277cdb4a2a069675092089385a0e2bfb941a19400815e7694650023e9064672cb7,
0x27f4911c7884936e567f52848278a82750905aafc2106ad4b943593a0869506aa40501abd1ec00,
0x1f8000c9c21f84941e8aa8828802c81f800a82a9092bf0841ab9437930584eef8418304bafa74c7e,
0x121074f55faa0f5291b61353b899066b558134009407ead318088491210757ea8291b613626ac1ad,
0x9e1da0a1a5a6cdb0a0001f84dc62a0aa4327081e9d4db4f68a3d4284eef84182993acc09c2800049,
0x54158c5722388ee3f864b7729dd6ea29b4039885c00a0e314c28001839c926878651edfb81482,
0xa8007aa756969e8224e168c30e2dcb941aa81df1216f58961420380002406abf068008e2467204d,
0x68008224b93a0230c37b72e5715380a84936ea09d41e0681a001491e1627685a266a2b20a80aac6,
0xca5cb482c25c924caa971406b52bd01406001e690456721dd8eed0728396fe7249838069a5a6cdb,
0xbf2fdbfc5e0a04d2ddba6de29999fb471fd019d77563e0180014d838b01a8fdc88fa4172de095ad3,
0x61b20775c0849ba75dd58a6430e67249a1e7a2787ed24126d8c60320a0001fdc88ec1a0023a5f302,
0x854574722975dce755d086643491eb8e1ca0e4db5da72498499d7180db2393a768202a0030238e2c,
0xa9fb209b88b0186e9d78a4380a000848fd7d8189f01800243c5439814e19c9ba49a1e9e1e80e000,
0x3861d144db8a4800e438001838b02a05dba1467c875e886e050a8008a438185c3ad02a000285ddc0,
0x70eb4184b0776d71b0221512024cc1a8454001e8199da952a625c934ec54002123f5269f1e886e05,
0xe11824030013c6b9089022356607194007ae380e1ba6de2915243c543972a050968a9d8db0e000,
0x184b0c0afc2649722965bf6a8b4ad755ec9bfc39c6042815b41794c6cc65778036b5ae93c6600297,
0x19d2f0a80045c6e3124c938c248066848fd1b0b0184691980025c8ab49570e6053846c001ba6deb4,
0x115647f8a414af7915346c4380002a0e21970d199725b35e5419a296e8512ee1d2de05b9a690b0c2,
0xaf4407f40964d5855ae3379fec96456b845000be930a8a884703164af5b9141fd604fa11400972d7,
0x291b64d98914013001fd04cfaa99a95bd6c101e4724831424f871ae04c0018a501153b5885f112a6,
0xa250278ce187587bf1edbf5d9636ff4345e0e032b92d80c254114b004ebd02c4410ee358961c948b,
0x81838b07a04c0005619599eb30a76a29ed080008a4172ee7c0801586643c55667ade88e21e814c2,
0x49849a8024ad1c30ca43b91ca0c275b981e086bf080007ec826e1867002a4de3004c3388605385b7,
0x90c2a064db5eefcbf6ff17853064006198370c61ad02a0029b36d7bbf2fdbfc5e14d868b272701eb,
0x90f230e5cac627261d261261e525e80640008302c1174c1b080e000bf2fdbfc5e14c20000200e63b,
0xb201e00208938c3c8e5cad3186f4314e2d7319dd58950bcc8c0a8000660892e4e8083861a2c0a9c0,
0x942a07924525b77a21e995260780036e766de654984987a75a83187a01e940327094780ad81b5dc,
0xc0afc6d09925c8abf6a8b4ad7bfc39c605e1094c6cc65778036b5ae93c250021990deb8e03972987,
0x13eb44bc613064b6220204c00619c00785470d1996d17ad0d73186e9524e1c4c218520b26086dcb0,
0xa2d31ad3186f5e80c42223120a86f341819000138552715d1c8a62e7f41909420c09777001e70d19,
0x15ca17ec250020a7fe2e6e851874220012436e8b9d9e830928078008151c4920892e4e36cc3c8e5c,
0x1b028bafcbf44615eff7ec5e284871062c1ae4172de6782d2b4c32018004164106a4404c288b8bb,
0x26d2e4c54e531fd111c5af6db0f428001ba144572de1d7ee05884a12ee3e9047332825000258e97c,
0xad2d2092a07809b2c13d25a54358239324da78b5310352ad2cbd1c510ada57c8b40c9a4d82a000d0,
0x1040039c96224440c6bd7f5935a95f2e10377900aa32902ae30e0006d14e716db0f54c54ca40c400,
0xbfc5e0a9c30c980b4de01064e3051d204e7114d026d2e4c4317f444af42a0013d0e045000350a6e0,
0x8c0070c3265180b4d1d205977f52e64cd05a95f1150b13c00c09825cc60ad1c37097f11800bf2fd,
0x11afcbf4200aaff1784fad2d2092a026c9c4f496950d608e4c2d4c40d65bbd1c510ada57c8b40134,
0xaa03b515675210311c0011c35af41003254030006d1630d400258d69502a001fb81482988146dc77,
0x859be719a114c006b5ae6b12a14400515675210313c00ad2d209092a809b491b771e66a0c7751c0c,
0x51454001246ddc799a830580c1dde051ce713c3b7eaa823c92b9ee31445377a18369009205300240,
0x1de40c5f17c006ad671286b001450d44aaf4796ac4440131ca5c4b6c5f001b771e669d4791484a,
0xb8c310000c1ac5f0d5166919f12941479e96be350d400514350ec4aaf6a8690433c5154e6846b435,
0x8de65788369a031000819a0771064ea72083042765eb27820239c540d4820c6bd110434c55b23042,
0x53d615acf710400255ae8f61876c35002fcbf420bfc5e11dc30c9c2602d314cdb77c9b1243143147,
0x14c0011e1e14a486b5b2aaefb71af0bc42c11c001280f922f16b5b2aaefb71847001de26a5d10c00,
0x1dd472044f2f5fa0d654042bd58ca010c4714c5212a1e0400014d3475891aac53001db23a5daadd6,
0x5818211b1636cd28224b93924a860230cc46ddc75c132999c26fe5c465c505ad2b9ef66f1e610683,
0x652c397c27938c40400024835209b74909b95b16258975703500016031b7aa03b505452903500302,
0x808c3311b75c132709bf97119ad2e7bd9bc28c416c8688a90f76e8e04000040200c5e60d6d270d30,
0x93860821730c4003163e72e398ec06414c88844d042ffbf7025818211b162c0db34a0892e4e492a1,
0x78a7f0ec00032a80ed67789da9fe812c1b720538716e537126a9e9e34835001825d8db70878ad07c,
0x5b5c529ee537035001ab10de2a04815b69e148430006ba7043001249fcdb1de9c1ac41000829e1b7,
0x3582a9508f112e3af4516d00758ceb29df0522354444100035105b723ed07018010cdb1e16f20538,
0x4e29e714b949ae5600dc10c0036cd2491491e1b77a8811f24c93938821c52e6e5600dc1612658aa7,
0x8e23b8fe478643972a2101831bf420bfc3b03035104430529e9d4810300010c8130a759952610c00,
0x8ee4141446581828224b2c0db809245c9c70c4008663e3141a7223b91dca0c410000109041a159c8,
0xd400416419101304c008663e7adee8f24404c310000cbf3020c4068e63c72c59030000405672e39,
0x45c6e3124c938c21c4d587920b24ad821b7336546d0b02649722ad7aa042531b3195de00dad6ba4f,
0x6cede105de338036ba5893e5381c430013c6ba97902041040042d084f03b00241911eb70039c625b,
0x45d8b1b8c49324eb24ad06e086d0b0c909c10d4e6de6605816001c03c8c2b92d76dc72109415303d,
0x8a62e7f40c8e83104e398f1ca61efcbf420bfd8670d19ad0168b1eb7ba41030000d5ee320758865b,
0xa28cd950b026c8a44899b5ea8b24426d14c6cc65778036b9ad93c35001bb6e266058008552715d1c,
0x848fd11c00050d58c843001ba729b78a62ec62b461c3945c6e312219324e0521ebf4c2482052b6ff,
0x85527031ca61efcbf45ebfc35001fb059868b1c3465c046c1596c4311dca61efcbf435bfc5e0d400,
0x7ade787a32354350022c60deb8f06105e7c9c9e88783a1a66e148008543f6e84f000138e63c7ac35,
0xc0048c4110400829ff8ba326e8ca38453002440d60a7fe2e6ed8670c4f7ec52054226ea3c8421d,
0x62d87bf0c845c6e884adbf4c2814b0bfc9c2655417ad7b24426d14c4c5b3226a8105de00dae6b64f,
0x61efc032fd17aff00c007ec1661a2c70d19700750540d96ee410c721aa549305311dba729b78a6b4,
0xd855fb11c1610cff0340075dce49e301be2c46c43034000d5ee416398f0038543f13e2e729ff,
0x6ec4f619fb70c520542275e3c8421d7ade787a3235435001ee4163c035ff8b9bb13e2c7ec1514c0d,
0x130150022e2ec430022c96c1546dd711c438f0d746254b9a1d1982c81669308674bc410020a7fe2e,
0x3187bf05ebf6ff0340000c0d91035056150fdd700c007ec16619c3465c0970417ae3c10c1875c15,
0xbf420bfd868b05e70d191d6b44c94e62c6e3124c6d0ad06ec92c3247f5935a83b054008552775dca,
0x998140d400055d7054008c06f380166ee2e99863058008b23246c63058006e9ca8a62e99987bf1b7,
0x270640ec0025ede0f55153db93f0a66b94a88cc005400035fb0581511ce00d5bb406320500d0022e,
0x2243daa1515a0516e4a64562304400410fe4f53a6ddfd99ebe0443b959b405441002339dde70fc00,
0x13ea0b4c4704400120494e95822440aa04f0001d0850eb79e7766a8101696410811c006d011056de,
0xa9ec7345df11c0004656c909c27c641204906ebe7f54b561bc102c7aa1d90440026497046beb05fd,
0x1041199db74d5b46f2be7f41211c9925ea7100085a6e3420514e50046903a300800256c909c27c1b,
0x5a0a7fe2e6ed868b23270d191d488970ca3806d1561ec0afc4c8e1ad43fbf4c69324e80c6ebfc5e,
0x732066332c3f0020a7fc731541170d19b49322725625c16001800bc11002398f1cb8e803905ee,
0x4645db49322c09c95897120008c03f568148788179e9e11c008b0168c03f0521e79e9e2066832c16,
0x2069e02c006ec17059e6990485f0c7c0a56b4c32b489702d5caf489026a902c0011e0a7fc111cdc3,
0x32db76d0772040b475d31b9321200015a3a00c03001058e84d159cb02e2e0d662879ff8c0cb131e7,
0x6ddd174de79d532204364bc6ea266981436002298b9ff49d377ec08999051323a134c8885cb2de62,
0x135cb8ec3f0d84705a64798080020a7fc73045c34645db49322c09c25e560fc004de300fcb70521e,
0x72e398ec3fb4905134162c05d4bc6e8cca9bf2fdbfc5e1c0360009c25e56058007ec082090505e3a,
0x11ebe6d03d014aa5a2a96e5004545188c47001fd5008aaa4404fd691291169047002339ddea0fc00,
0x6904a002beae5b40ec0f52e65b7826016d72504f001dc7aae3b5c4777d1f7f6beae43b09a6511c00,
0xb4ea0076c76fdbcb5d4bb2dfd25021af805b78210004f7f51f52d402308ab7aa833c404fd6912911,
0x84fe4111f7f6beae5b403ede01494b5c2699407056560140008654958cd13d407f4210009911c4a,
0x2991514623014007f54022aa81016964108054000ec49af91f7f40f00254958cd0ed40af9fd01c00,
0xad416bf603bfc5e0fc6e01667104072640fb4ea00750e771eab8ed7056beae5b40f42d54568a9db9,
0x1c000221515ca54860a7fc1170d19971320da3a415ee1d6398f2323286d318553822193b0287afc,
0x21ff13005000872882bad45a32e0a021047c4ac84008001a51393502c3e0200085457295ff20870,
0x121bb0162c60dee8e84d5f0c7c0afc72de68e6fdb4c17bfc329705eb482c05932716d401dfb20a64,
0x2049f7f41264d2ea9d6a340b8034008e63c72e3a7b80d7fe2e6ee2c14c0b0002416eb4601c302000,
0xb489b0a8962d6f41095f3dd004d00f00194708294c24e475fd09c38b39df03c00272d270d9447597,
0x799b71defd082ff0205ea800d2c00f4a46e3124c7f51d49593205c339c450a008001325711997c0f,
0x2c2a1808c4491704c9c26fd19ad2e75e0ea28d4d00c00bf2fd17aff034007ee0508c820d66211afc,
0x38039040502d0508a3a1340672c258ee298b8c8884b775c080311c03702119825820892e4e36cd2,
0x1d172a4302c000300d0423a0c4080000100a13010038663e7b8c58e8050000100a0f84f13c5004,
0x490db02d79031c88e23b8fe7f0e6211dd28204c29d52605265020008ea4391186c55eb7001e0640c,
0x8140c4e29e714b936ee56028a0dcec9393b2fc0f0008130a75a28db0300085457472298b808739d5,
0x4c429938f52fd3b040009da8a36c100000f8e83103c007201a8e23b8fc142dc258a5ca0e6216de78,
0xbfebfaf4120f6e3b500a07ea20180053153290120023a90e4461b157ac3981410309383cdbd9665c,
0x4e0f3714b94c52eb94f57f4379324e4ec1b2feb4a2832708dbbe176bf2750c254bf40d0709611089,
0x745f69d5282040800022018087ec826384303c186e80b6de299e010722388ee3f0521e0e6218140c,
0x2f0114e1c52e4080023010c142de1e6dde70229e204c29d5e502a05886690e40800289a283302800,
0x1452d378c9872996e409002b7b550d0f451545b914228852258100a001c806a388ee3f0220a7fe2e,
0x4e9627f4d9952be2650daa152029bd0240036254b9898aa00a6f42c54ad8436be7f44002558b8c8b,
0x24002126e30a899d83937e8a028006de103861d0e839171edbf26ebf40d765dc1b6ffad4622c009,
0x223a90e4461b157ae38702050263004df67e1f34a27630808001ff8b8179f1e88780a6dc09841f6,
0x635df02c07000340bc0c002d7b603202c006d1b55480a00011235c00b86d2c2b518809001fb2098e,
0x996b50e6036357301c008ea43911eb7a238879c761efcbf40dbfc070244b028c2afa657f43947e33,
0x5f1dd024000d03c020000221549d21829ff8b9b7754175100c70007720768ee3fb41dd2c04b3086d,
0x8ccfb485fb1f408000a1739fb8540b0029a0e6722844b7ed447a21e1d2b518a036800a001c806ad0,
0x140901807829ff8b808020000040200e3c1640900008700098ea43911eb8f0170280b9c83a0e66e,
0x83e13c4f140100e00e198f8050240601c0849c4c7ec43638010000100a0f84f13c5004038038663e,
0x402
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 863 69 0x1800000000002fd000000000005fe000000000001bc0000000000000000000080000000000000100000010100500100011010000044400000010012111110098c1410a3dc87e000000000000400000000000000000000004004000000000400008000800000444000012000080004081461200270201f0000000000000000000000000000000011000110000000000000000000001100000000000000000000001300008a04c2880402010400492000400090414414018000010110032180131101132a000110018013001013112031800080700000400a20d60000000020028a000000000080800a38300820020011511155d1810012401301be80000000206260049c64010140558065004040004133b232333020a29820b776726777028a28824b776776777000000000010109011111110112412492592cb208a69a29777eaeee0c888888974a28925920924925944964864dbb9fbbfdd3b800000000000000022080000000080830080800800000000000000400000000000020000800000800000000820410c020100b2c828a202098622a6ba3204b7f66662762565645405428200000a22031100200404604064011401010457767277766fcbe900d46049000643724204c600464442600007532302531331575f8ffcbe357f17ffffd7
      ((0, Nat.shiftLeft 1 133) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 130 (fun hT_130_0 => (split_var 127 (fun hT_127_0 => (split_var 132 (fun hT_132_0 => (split_var 128 (fun hT_128_0 => checkRef_sound leaf_0_ok a hT_128_0) (fun hF_128_1 => checkRef_sound leaf_1_ok a hF_128_1) hT_132_0)) (fun hF_132_2 => checkRef_sound leaf_2_ok a hF_132_2) hT_127_0)) (fun hF_127_3 => checkRef_sound leaf_3_ok a hF_127_3) hT_130_0)) (fun hF_130_4 => (split_var 133 (fun hT_133_4 => checkRef_sound leaf_4_ok a hT_133_4) (fun hF_133_5 => checkRef_sound leaf_5_ok a hF_133_5) hF_130_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
